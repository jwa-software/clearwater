(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Signature.
From Clearwater Require Import Expression.
From Clearwater Require Import Database.
From Clearwater Require Import Aggregation.

Local Open Scope principia_container_scope.

(* The second property: a query counts each key of its grain at most once
 * within a group. This file holds the keys that an expression keeps, and
 * the separation of the two sides of a join that the rules for keys need.
 *)
Module Multiplicity. (* Multiplicity *)

(* The keys of an expression, carried up from the key that the signature
 * gives each relation: sets of attributes on which the expression is meant
 * to hold each tuple at most once, on every database that fits the
 * signature. That it does is a law of its own; this is the rules alone.
 * A scan has the key of its relation, at the table alias of the scan. A
 * filter and a semijoin keep the keys of the side they keep tuples of,
 * since they only take tuples away. A projection keeps the keys that lie
 * inside the attributes it keeps. A join keeps the keys of its left side
 * when [b] alone is a key of its right side, since then a tuple on the left
 * meets at most one partner; the union of a key of each side; and the keys
 * of its right side when [a] alone is a key of its left side. A left join
 * has the first two and not the third: the tuples of its left side that
 * have no partner all read [Null] on the attributes of the right side.
 * [Distinct] keeps the keys of what it is over, since it only lowers
 * multiplicities, and over a projection onto [c] has [c] as well. An
 * aggregate has its grouping attributes, the empty set when there are
 * none, since its result is then one tuple. "[b] alone is a key" is read
 * as "some key lies inside the set of [b]", since a set that holds a key
 * is one too.
 * [s] is the signature and [e] the expression. Returns the keys of [e]; a
 * key may be listed more than once.
 *)
(* Multiplicity.keys *)
(* [Signature -> Expression -> List (Menge.Sorted Attribute.compare)] *)
Fixpoint keys (s : Signature) (e : Expression) {struct e}
  : List (Menge.Sorted Attribute.compare) :=
  match e with
  | Expression.Scan r a =>
      match Signature.find r s with
      | None     => List.Nil
      | Some rel =>
          match Signature.Relation.key rel with
          | None   => List.Nil
          | Some k =>
              List.Cons
                (Menge.Sorted.insert (Product.introduction a k)
                  (Menge.Sorted.empty Attribute.compare))
                List.Nil
          end
      end
  | Expression.Filter _ e' =>
      keys s e'
  | Expression.Join a b e1 e2 =>
      let keys1 := keys s e1 in
      let keys2 := keys s e2 in
      ((match List.filter
                (fun (key : Menge.Sorted Attribute.compare) .
                   Menge.Sorted.test.included key
                     (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                keys2 with
        | List.Nil      => List.Nil
        | List.Cons _ _ => keys1
        end)
       ++ List.bind keys1
            (fun (key1 : Menge.Sorted Attribute.compare) .
               List.map (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                 keys2)
       ++ (match List.filter
                   (fun (key : Menge.Sorted Attribute.compare) .
                      Menge.Sorted.test.included key
                        (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare)))
                   keys1 with
           | List.Nil      => List.Nil
           | List.Cons _ _ => keys2
           end))%list
  | Expression.Aggregate ks _ _ =>
      List.Cons (Menge.Sorted.convert.from.list Attribute.compare ks) List.Nil
  | Expression.Project c e' =>
      List.filter
        (fun (key : Menge.Sorted Attribute.compare) .
           Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare c))
        (keys s e')
  | Expression.Distinct e' =>
      match e' with
      | Expression.Project c _ =>
          List.Cons (Menge.Sorted.convert.from.list Attribute.compare c) (keys s e')
      | _ => keys s e'
      end
  | Expression.SemiJoin _ _ e1 _ =>
      keys s e1
  | Expression.LeftJoin _ b e1 e2 =>
      let keys1 := keys s e1 in
      let keys2 := keys s e2 in
      ((match List.filter
                (fun (key : Menge.Sorted Attribute.compare) .
                   Menge.Sorted.test.included key
                     (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                keys2 with
        | List.Nil      => List.Nil
        | List.Cons _ _ => keys1
        end)
       ++ List.bind keys1
            (fun (key1 : Menge.Sorted Attribute.compare) .
               List.map (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                 keys2))%list
  end.

(* The table aliases that the attributes of a tuple of an expression can
 * have: the alias of each scan, carried up; a projection has the aliases
 * of the attributes it keeps, and an aggregate those of its grouping
 * attributes and the empty alias, under which it names its results.
 * [e] is the expression. Returns the set of the aliases.
 *)
(* Multiplicity.aliases *)
(* [Expression -> Menge.Sorted Ascii.String.compare] *)
Fixpoint aliases (e : Expression) {struct e} : Menge.Sorted Ascii.String.compare :=
  match e with
  | Expression.Scan _ a =>
      Menge.Sorted.insert a (Menge.Sorted.empty Ascii.String.compare)
  | Expression.Filter _ e' =>
      aliases e'
  | Expression.Join _ _ e1 e2 =>
      Menge.Sorted.union (aliases e1) (aliases e2)
  | Expression.Aggregate ks _ _ =>
      Menge.Sorted.insert (Ascii.String.convert.from.list List.Nil)
        (Menge.Sorted.convert.from.list Ascii.String.compare (List.map Attribute.alias ks))
  | Expression.Project c _ =>
      Menge.Sorted.convert.from.list Ascii.String.compare (List.map Attribute.alias c)
  | Expression.Distinct e' =>
      aliases e'
  | Expression.SemiJoin _ _ e1 _ =>
      aliases e1
  | Expression.LeftJoin _ _ e1 e2 =>
      Menge.Sorted.union (aliases e1) (aliases e2)
  end.

Module test. (* Multiplicity.test *)

(* Whether the two sides of every join of an expression are kept apart: no
 * table alias is on both sides, the attribute [a] of [Join a b e1 e2] is
 * not under an alias of [e2], and [b] not under one of [e1]. The rules of
 * [keys] for a join read [a] on the left and [b] on the right; were [a] on
 * the right, the condition [a = b] would not involve the left side at all,
 * and a key of the left side would not survive. A semijoin keeps the
 * tuples of its left side alone, so only that side is asked.
 * [e] is the expression. Returns [true] when every join of [e] is so.
 *)
(* Multiplicity.test.separated *)
(* [Expression -> Bool] *)
Fixpoint separated (e : Expression) {struct e} : Bool :=
  match e with
  | Expression.Scan _ _ =>
      true
  | Expression.Filter _ e' =>
      separated e'
  | Expression.Join a b e1 e2 =>
      (separated e1 && separated e2
       && Menge.Sorted.test.included
            (Menge.Sorted.intersection (aliases e1) (aliases e2))
            (Menge.Sorted.empty Ascii.String.compare)
       && Bool.negate (Menge.Sorted.test.member (Attribute.alias a) (aliases e2))
       && Bool.negate (Menge.Sorted.test.member (Attribute.alias b) (aliases e1)))%bool
  | Expression.Aggregate _ _ e' =>
      separated e'
  | Expression.Project _ e' =>
      separated e'
  | Expression.Distinct e' =>
      separated e'
  | Expression.SemiJoin _ _ e1 _ =>
      separated e1
  | Expression.LeftJoin a b e1 e2 =>
      (separated e1 && separated e2
       && Menge.Sorted.test.included
            (Menge.Sorted.intersection (aliases e1) (aliases e2))
            (Menge.Sorted.empty Ascii.String.compare)
       && Bool.negate (Menge.Sorted.test.member (Attribute.alias a) (aliases e2))
       && Bool.negate (Menge.Sorted.test.member (Attribute.alias b) (aliases e1)))%bool
  end.

End test. (* Multiplicity.test *)

Module keys. (* Multiplicity.keys *)

(* Every attribute of a key of an expression is under one of the aliases
 * of the expression, so a key of one side of a separated join names no
 * attribute of the other side.
 *)
(* Multiplicity.keys.coverage *)
Theorem coverage
  : forall (s : Signature) (e : Expression) (b : Menge.Sorted Attribute.compare) (x : Attribute),
      keys s e contains_member b ->
      Menge.Sorted.test.member x b = true ->
      Menge.Sorted.test.member (Attribute.alias x) (aliases e) = true.
Proof.
  intros s e.
  (* A list chosen by whether another list is empty holds only what the
   * chosen list holds; the rules of a join choose so. *)
  lemma chosen
    : forall (l : List (Menge.Sorted Attribute.compare)) (ks : List (Menge.Sorted Attribute.compare))
        (y : Menge.Sorted Attribute.compare),
        (match l with | List.Nil => List.Nil | List.Cons _ _ => ks end) contains_member y ->
        ks contains_member y.
  { intros l ks y.
    match &l with | | k0 l0 end.
    - intro h.
      simpl in &h.
      ex &h quodlibet.
    - intro h.
      ipso &h. }
  lemma listed
    : forall (c : List Attribute) (x : Attribute),
        c contains_member x ->
        Menge.Sorted.test.member (Attribute.alias x)
          (Menge.Sorted.convert.from.list Ascii.String.compare (List.map Attribute.alias c)) = true.
  { intros c x hx.
    let proof hm := List.mapping.preservation.membership Attribute.alias &x &c &hx.
    modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hm |- g.
    ipso &g. }
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project c (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - intros k x hk hx.
    simpl keys in &hk.
    simpl aliases in |- *.
    match (Signature.find &r &s) with | | rel end |- ef.
    + simpl in &hk.
      ex &hk quodlibet.
    + match (Signature.Relation.key &rel) with | | c end |- ec.
      * simpl in &hk.
        ex &hk quodlibet.
      * (* [simpl] would unfold the set into its tree, so the one key is
         * stated as it is written. *)
        lemma ek
          : k = Menge.Sorted.insert (Product.introduction &a &c) (Menge.Sorted.empty Attribute.compare)
            \/ Falsum.
        { ipso &hk. }
        match &ek with | ek' | f end.
        -- leibniz &ek' in &hx.
           modus aequans (Menge.Sorted.insertion.membership _ _ _), &hx |- hx'.
           match &hx' with | exa | hxe end.
           ++ leibniz &exa in |- *.
              modus aequans (Menge.Sorted.insertion.membership _ _ _), (disjoin (refl &a), _) |- g.
              ipso &g.
           ++ leibniz (Menge.Sorted.emptiness Attribute.compare &x) in &hxe.
              ex &hxe quodlibet.
        -- ex &f quodlibet.
  - intros k x hk hx.
    simpl keys in &hk.
    simpl aliases in |- *.
    ipso (&IH &k &x &hk &hx).
  - intros k x hk hx.
    (* [simpl keys] would unfold the recursive calls too, so the keys of a
     * join are stated as the definition writes them. *)
    lemma hk'
      : ((match List.filter
                 (fun (key : Menge.Sorted Attribute.compare) .
                    Menge.Sorted.test.included key
                      (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
                 (keys &s &e2) with
          | List.Nil => List.Nil
          | List.Cons _ _ => keys &s &e1
          end)
         ++ List.bind (keys &s &e1)
              (fun (key1 : Menge.Sorted Attribute.compare) .
                 List.map (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                   (keys &s &e2))
         ++ (match List.filter
                    (fun (key : Menge.Sorted Attribute.compare) .
                       Menge.Sorted.test.included key
                         (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare)))
                    (keys &s &e1) with
             | List.Nil => List.Nil
             | List.Cons _ _ => keys &s &e2
             end))%list contains_member k.
    { ipso &hk. }
    simpl aliases in |- *.
    modus aequans (List.membership.distributivity.over.concatenation _ _ _), &hk' |- hk1.
    match &hk1 with | hA | hBC end.
    + let proof m := &IH1 &k &x (&chosen _ _ _ &hA) &hx.
      modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &m, _) |- g.
      ipso &g.
    + modus aequans (List.membership.distributivity.over.concatenation _ _ _), &hBC |- hk2.
      match &hk2 with | hB | hC end.
      * modus aequans (List.binding.membership _ _ _), &hB |- hb.
        match &hb with | k1 hb' end.
        match &hb' with | hk1' hm end.
        modus aequans (List.mapping.membership.specification _ _ _), &hm |- hm'.
        match &hm' with | k2 hm'' end.
        match &hm'' with | hk2' ek end.
        leibniz &ek in &hx.
        modus aequans (Menge.Sorted.union.membership _ _ _), &hx |- hx'.
        match &hx' with | hx1 | hx2 end.
        -- let proof m := &IH1 &k1 &x &hk1' &hx1.
           modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &m, _) |- g.
           ipso &g.
        -- let proof m := &IH2 &k2 &x &hk2' &hx2.
           modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin _, &m) |- g.
           ipso &g.
      * let proof m := &IH2 &k &x (&chosen _ _ _ &hC) &hx.
        modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin _, &m) |- g.
        ipso &g.
  - intros k x hk hx.
    lemma ek
      : k = Menge.Sorted.convert.from.list Attribute.compare &ks \/ Falsum.
    { ipso &hk. }
    simpl aliases in |- *.
    match &ek with | ek' | f end.
    + leibniz &ek' in &hx.
      modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hx |- hl.
      let proof m := &listed &ks &x &hl.
      modus aequans (Menge.Sorted.insertion.membership _ _ _), (disjoin _, &m) |- g.
      ipso &g.
    + ex &f quodlibet.
  - intros k x hk hx.
    lemma hk'
      : List.filter
          (fun (key : Menge.Sorted Attribute.compare) .
             Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare &c))
          (keys &s &e') contains_member k.
    { ipso &hk. }
    simpl aliases in |- *.
    modus aequans (List.filtering.specification _ _ _), &hk' |- hf.
    match &hf with | _ hi end.
    modus aequans (Menge.Sorted.inclusion.reflection _ _), &hi |- hi'.
    let proof hm := &hi' &x &hx.
    modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hm |- hl.
    ipso (&listed &c &x &hl).
  - intros k x hk hx.
    match &e' with
    | r a
    | p e''
    | a b e1 e2
    | ks gs e''
    | c e''
    | e''
    | a b e1 e2
    | a b e1 e2
    end.
    + ipso (&IH &k &x &hk &hx).
    + ipso (&IH &k &x &hk &hx).
    + ipso (&IH &k &x &hk &hx).
    + ipso (&IH &k &x &hk &hx).
    + lemma ek
        : k = Menge.Sorted.convert.from.list Attribute.compare &c
          \/ keys &s (Expression.Project &c &e'') contains_member k.
      { ipso &hk. }
      match &ek with | ek' | hk' end.
      * leibniz &ek' in &hx.
        modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hx |- hl.
        ipso (&listed &c &x &hl).
      * ipso (&IH &k &x &hk' &hx).
    + ipso (&IH &k &x &hk &hx).
    + ipso (&IH &k &x &hk &hx).
    + ipso (&IH &k &x &hk &hx).
  - intros k x hk hx.
    ipso (&IH1 &k &x &hk &hx).
  - intros k x hk hx.
    lemma hk'
      : ((match List.filter
                 (fun (key : Menge.Sorted Attribute.compare) .
                    Menge.Sorted.test.included key
                      (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
                 (keys &s &e2) with
          | List.Nil => List.Nil
          | List.Cons _ _ => keys &s &e1
          end)
         ++ List.bind (keys &s &e1)
              (fun (key1 : Menge.Sorted Attribute.compare) .
                 List.map (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                   (keys &s &e2)))%list contains_member k.
    { ipso &hk. }
    simpl aliases in |- *.
    modus aequans (List.membership.distributivity.over.concatenation _ _ _), &hk' |- hk1.
    match &hk1 with | hA | hB end.
    + let proof m := &IH1 &k &x (&chosen _ _ _ &hA) &hx.
      modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &m, _) |- g.
      ipso &g.
    + modus aequans (List.binding.membership _ _ _), &hB |- hb.
      match &hb with | k1 hb' end.
      match &hb' with | hk1' hm end.
      modus aequans (List.mapping.membership.specification _ _ _), &hm |- hm'.
      match &hm' with | k2 hm'' end.
      match &hm'' with | hk2' ek end.
      leibniz &ek in &hx.
      modus aequans (Menge.Sorted.union.membership _ _ _), &hx |- hx'.
      match &hx' with | hx1 | hx2 end.
      * let proof m := &IH1 &k1 &x &hk1' &hx1.
        modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &m, _) |- g.
        ipso &g.
      * let proof m := &IH2 &k2 &x &hk2' &hx2.
        modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin _, &m) |- g.
        ipso &g.
Qed.

End keys. (* Multiplicity.keys *)

Module aliases. (* Multiplicity.aliases *)

(* Every tuple that an expression holds in the natural numbers names its
 * attributes with aliases of the expression; a tuple that does not is
 * annotated with zero. Said as a disjunction, as [Database.Aliased] is.
 * It needs nothing of the database: a scan sets one alias on every
 * attribute of what it reads.
 *)
(* Multiplicity.aliases.coverage *)
Theorem coverage
  : forall (d : Database Nat0.Fast) (e : Expression) (t : Tuple),
      Tuple.Covered (aliases e) t
      \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
           (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
             (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d e)
         = Nat0.Fast.Zero.
Proof.
  intros d e.
  (* Each pair of a tuple asks one [Bool], so whether a tuple is covered is
   * decided without an axiom. *)
  lemma decided
    : forall (s : Menge.Sorted Ascii.String.compare) (t : Tuple),
        Tuple.Covered s t \/ ~ Tuple.Covered s t.
  { intros s t.
    match &t with | | q (t' by IHt) end per List.induction.
    - ipso (disjoin I, _).
    - simpl Tuple.Covered in |- *.
      match (Menge.Sorted.test.member (Attribute.alias (Product.first &q)) &s) with | | end |- hm.
      + match &IHt with | hc | hn end.
        * ipso (disjoin (conjoin (refl true), &hc), _).
        * lemma n : ~ (true = true /\ Tuple.Covered &s &t').
          { intro h.
            match &h with | _ h2 end.
            ipso (&hn &h2). }
          ipso (disjoin _, &n).
      + lemma n : ~ (false = true /\ Tuple.Covered &s &t').
        { intro h.
          match &h with | h1 _ end.
          ex &h1 quodlibet. }
        ipso (disjoin _, &n). }
  lemma widened
    : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
        (t : Tuple),
        (forall (y : Ascii.String),
           Menge.Sorted.test.member y s1 = true -> Menge.Sorted.test.member y s2 = true) ->
        Tuple.Covered s1 t -> Tuple.Covered s2 t.
  { intros s1 s2 t.
    match &t with | | q (t' by IHt) end per List.induction.
    - intros _ _.
      ipso I.
    - intros h hc.
      simpl Tuple.Covered in &hc.
      match &hc with | h1 h2 end.
      ipso (conjoin (&h _ &h1), (&IHt &h &h2)). }
  lemma joined
    : forall (s : Menge.Sorted Ascii.String.compare) (t1 : Tuple) (t2 : Tuple),
        Tuple.Covered s t1 -> Tuple.Covered s t2 -> Tuple.Covered s (t1 ++ t2)%list.
  { intros s t1 t2.
    match &t1 with | | q (t' by IHt) end per List.induction.
    - intros _ h2.
      ipso &h2.
    - intros h1 h2.
      simpl Tuple.Covered in &h1.
      match &h1 with | h11 h12 end.
      ipso (conjoin &h11, (&IHt &h12 &h2)). }
  lemma renamed
    : forall (s : Menge.Sorted Ascii.String.compare) (a : Ascii.String) (t : Tuple),
        Menge.Sorted.test.member a s = true -> Tuple.Covered s (Tuple.set_alias a t).
  { intros s a t.
    match &t with | | q (t' by IHt) end per List.induction.
    - intros _.
      ipso I.
    - intro h.
      ipso (conjoin &h, (&IHt &h)). }
  lemma projected
    : forall (s : Menge.Sorted Ascii.String.compare) (c : List Attribute) (t : Tuple),
        (forall (x : Attribute),
           c contains_member x -> Menge.Sorted.test.member (Attribute.alias x) s = true) ->
        Tuple.Covered s (Tuple.project c t).
  { intros s c t.
    match &c with | | x (c' by IHc) end per List.induction.
    - intros _.
      ipso I.
    - intro h.
      lemma h' : forall (y : Attribute), &c' contains_member y ->
                   Menge.Sorted.test.member (Attribute.alias y) &s = true.
      { intros y hy.
        ipso (&h &y (disjoin _, &hy)). }
      ipso (conjoin (&h &x (disjoin (refl &x), _)), (&IHc &h')). }
  lemma named
    : forall (s : Menge.Sorted Ascii.String.compare) (gs : List Aggregator) (i : Nat0.Fast)
        (ks : List Attribute) (m : Database.Relation.T Nat0.Fast) (u : Tuple),
        Menge.Sorted.test.member (Ascii.String.convert.from.list List.Nil) s = true ->
        Tuple.Covered s (Aggregation.results i gs ks m u).
  { intros s gs.
    match &gs with | | g (gs' by IHg) end per List.induction.
    - intros i ks m u _.
      ipso I.
    - intros i ks m u h.
      ipso (conjoin &h, (&IHg _ &ks &m &u &h)). }
  (* A map that coincides with the empty one sums to zero. *)
  lemma vanished
    : forall (g : Tuple -> Nat0.Fast) (m : Database.Relation.T Nat0.Fast),
        (forall (k : Tuple),
           Nat0.Fast.mul (g k) (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k m)
           = Nat0.Fast.Zero) ->
        Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul g m) = Nat0.Fast.Zero.
  { intros g m h.
    lemma c
      : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul g m) (Map.Sorted.empty Tuple.compare).
    { simpl Map.Sorted.Annotated.Coincident in |- *.
      intro k.
      leibniz (Map.Sorted.Annotated.annotation.emptiness Tuple.compare Nat0.Fast.Zero &k) in |- *.
      let proof s1
        := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &g &k &m).
      leibniz &s1 in |- *.
      ipso (&h &k). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &c)
      in |- *.
    ipso (Map.Sorted.Annotated.sum.emptiness Tuple.compare Nat0.Fast.add Nat0.Fast.Zero). }
  (* A tuple that is not covered is no image of a pushforward whose images
   * are covered, wherever the map holds something. *)
  lemma pushed
    : forall (s : Menge.Sorted Ascii.String.compare) (h : Tuple -> Tuple)
        (m : Database.Relation.T Nat0.Fast) (t : Tuple),
        ~ Tuple.Covered s t ->
        (forall (k : Tuple),
           Tuple.Covered s (h k)
           \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k m = Nat0.Fast.Zero) ->
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h m)
        = Nat0.Fast.Zero.
  { intros s h m t hn hk.
    let proof p
      := (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           &h &m &t).
    leibniz &p in |- *.
    lemma each
      : forall (k : Tuple),
          Nat0.Fast.mul
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare (&h k) &t))
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k &m) = Nat0.Fast.Zero.
    { intro k.
      match (&hk &k) with | hc | hz end.
      - match (Ordered.equal_to Tuple.compare (&h &k) &t) with | | end |- he.
        + let proof keq
            := (modus aequans
                 (@Ordered.comparison.equality.reflection _ Tuple.compare _ _ (&h &k) &t), &he).
          leibniz &keq in &hc.
          ex (&hn &hc) quodlibet.
        + match (Nat0.Fast.multiplication.annihilation
                  (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &k &m)) with | z _ end.
          ipso &z.
      - leibniz &hz in |- *.
        match (Nat0.Fast.multiplication.annihilation
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare (&h &k) &t))) with | _ z end.
        ipso &z. }
    ipso (&vanished _ &m &each). }
  (* The same for the concatenations of a join: a pair of covered tuples
   * is covered by the union. *)
  lemma convolved
    : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
        (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast) (t : Tuple),
        (forall (k : Tuple),
           Tuple.Covered s1 k
           \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k m1 = Nat0.Fast.Zero) ->
        (forall (k : Tuple),
           Tuple.Covered s2 k
           \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k m2 = Nat0.Fast.Zero) ->
        ~ Tuple.Covered (Menge.Sorted.union s1 s2) t ->
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul Tuple.compare
            (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2)
        = Nat0.Fast.Zero.
  { intros s1 s2 m1 m2 t h1 h2 hn.
    lemma u1
      : forall (y : Ascii.String),
          Menge.Sorted.test.member y &s1 = true ->
          Menge.Sorted.test.member y (Menge.Sorted.union &s1 &s2) = true.
    { intros y hy.
      modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &hy, _) |- g.
      ipso &g. }
    lemma u2
      : forall (y : Ascii.String),
          Menge.Sorted.test.member y &s2 = true ->
          Menge.Sorted.test.member y (Menge.Sorted.union &s1 &s2) = true.
    { intros y hy.
      modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin _, &hy) |- g.
      ipso &g. }
    let proof p
      := (@Map.Sorted.Annotated.convolution.specification _ _ _ _ _ _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2 &t).
    leibniz &p in |- *.
    lemma each
      : forall (k2 : Tuple),
          Nat0.Fast.mul
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t
              (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                (fun (k1 : Tuple) . (k1 ++ k2)%list) &m1))
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k2 &m2) = Nat0.Fast.Zero.
    { intro k2.
      match (&h2 &k2) with | hc2 | hz2 end.
      - lemma hk1
          : forall (k1 : Tuple),
              Tuple.Covered (Menge.Sorted.union &s1 &s2) (k1 ++ &k2)%list
              \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k1 &m1 = Nat0.Fast.Zero.
        { intro k1.
          match (&h1 &k1) with | hc1 | hz1 end.
          - ipso
              (disjoin
                (&joined _ _ _ (&widened _ _ _ &u1 &hc1) (&widened _ _ _ &u2 &hc2)), _).
          - ipso (disjoin _, &hz1). }
        leibniz (&pushed _ _ _ _ &hn &hk1) in |- *.
        match (Nat0.Fast.multiplication.annihilation
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &k2 &m2)) with | z _ end.
        ipso &z.
      - leibniz &hz2 in |- *.
        match (Nat0.Fast.multiplication.annihilation
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t
                  (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                    (fun (k1 : Tuple) . (k1 ++ &k2)%list) &m1))) with | _ z end.
        ipso &z. }
    ipso (&vanished _ &m2 &each). }
  lemma scaled
    : forall (f : Tuple -> Nat0.Fast) (m : Database.Relation.T Nat0.Fast) (t : Tuple),
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m = Nat0.Fast.Zero ->
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t (Map.Sorted.Annotated.scale Nat0.Fast.mul f m)
        = Nat0.Fast.Zero.
  { intros f m t hz.
    let proof s1
      := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           &f &t &m).
    leibniz &s1, &hz in |- *.
    match (Nat0.Fast.multiplication.annihilation (&f &t)) with | _ z end.
    ipso &z. }
  lemma added
    : forall (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast) (t : Tuple),
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1 = Nat0.Fast.Zero ->
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2 = Nat0.Fast.Zero ->
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
          (Map.Sorted.Annotated.add Nat0.Fast.add Nat0.Fast.Zero m1 m2)
        = Nat0.Fast.Zero.
  { intros m1 m2 t hz1 hz2.
    let proof a1
      := (@Map.Sorted.Annotated.addition.specification _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
           &m1 &m2 &t).
    leibniz &a1, &hz1, &hz2 in |- *.
    match (Nat0.Fast.addition.identity Nat0.Fast.Zero) with | z _ end.
    ipso &z. }
  lemma mapped
    : forall (m : Database.Relation.T Nat0.Fast) (t : Tuple),
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m = Nat0.Fast.Zero ->
        Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) m)
        = Nat0.Fast.Zero.
  { intros m t hz.
    modus aequans
      (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
        (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
      (refl Nat0.Fast.Zero) |- h0.
    let proof p
      := (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
           (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &t &m &h0).
    leibniz &p, &hz in |- *.
    ipso &h0. }
  lemma listed
    : forall (c : List Attribute) (x : Attribute),
        c contains_member x ->
        Menge.Sorted.test.member (Attribute.alias x)
          (Menge.Sorted.convert.from.list Ascii.String.compare (List.map Attribute.alias c)) = true.
  { intros c x hx.
    let proof hm := List.mapping.preservation.membership Attribute.alias &x &c &hx.
    modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hm |- g.
    ipso &g. }
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project c (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - intro t.
    match (&decided (aliases (Expression.Scan &r &a)) &t) with | hc | hn end.
    + ipso (disjoin &hc, _).
    + modus aequans
        (Menge.Sorted.insertion.membership &a &a (Menge.Sorted.empty Ascii.String.compare)),
        (disjoin (refl &a), _) |- ha.
      lemma hk
        : forall (k : Tuple),
            Tuple.Covered (aliases (Expression.Scan &r &a)) (Tuple.set_alias &a k)
            \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k (&d &r) = Nat0.Fast.Zero.
      { intro k.
        ipso (disjoin (&renamed _ _ &k &ha), _). }
      ipso (disjoin _, (&pushed _ _ _ _ &hn &hk)).
  - intro t.
    match (&IH &t) with | hc | hz end.
    + ipso (disjoin &hc, _).
    + ipso (disjoin _, (&scaled _ _ _ &hz)).
  - intro t.
    match (&decided (aliases (Expression.Join &a &b &e1 &e2)) &t) with | hc | hn end.
    + ipso (disjoin &hc, _).
    + ipso (disjoin _, (&scaled _ _ _ (&convolved _ _ _ _ _ &IH1 &IH2 &hn))).
  - intro t.
    match (&decided (aliases (Expression.Aggregate &ks &gs &e')) &t) with | hc | hn end.
    + ipso (disjoin &hc, _).
    + modus aequans
        (Menge.Sorted.insertion.membership
          (Ascii.String.convert.from.list List.Nil) (Ascii.String.convert.from.list List.Nil)
          (Menge.Sorted.convert.from.list Ascii.String.compare (List.map Attribute.alias &ks))),
        (disjoin (refl (Ascii.String.convert.from.list List.Nil)), _) |- he.
      match &ks with | | k0 ks' end.
      * (* No grouping: one tuple, the results alone, all under the empty
         * alias. *)
        let proof p
          := (Map.Sorted.Annotated.singleton.specification Tuple.compare Nat0.Fast.Zero
               (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil
                 (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                   (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e')
                 List.Nil)
               (Nat0.Fast.Positive Nat.Fast.Unity) &t).
        match
          (Ordered.equal_to Tuple.compare
            (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil
              (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e')
              List.Nil)
            &t)
        with | | end |- hq.
        -- let proof keq
             := (modus aequans
                  (@Ordered.comparison.equality.reflection _ Tuple.compare _ _ _ &t), &hq).
           let proof hr := &named _ &gs (Nat0.Fast.Positive Nat.Fast.Unity) List.Nil
                             (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                               (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e')
                             List.Nil &he.
           leibniz &keq in &hr.
           ex (&hn &hr) quodlibet.
        -- ipso (disjoin _, &p).
      * (* Grouping: each group, covered by the grouping attributes, then
         * the results under the empty alias. A group that is not covered
         * is no projection of a tuple, so it holds zero. *)
        lemma hu
          : forall (u : Tuple),
              Tuple.Covered (aliases (Expression.Aggregate (List.Cons &k0 &ks') &gs &e'))
                ((u ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs (List.Cons &k0 &ks')
                        (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                          (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e')
                        u)%list)
              \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
                   (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                     (Tuple.project (List.Cons &k0 &ks'))
                     (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                       (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e'))
                 = Nat0.Fast.Zero.
        { intro u.
          match
            (&decided
              (Menge.Sorted.convert.from.list Ascii.String.compare
                (List.map Attribute.alias (List.Cons &k0 &ks'))) &u)
          with | hcu | hnu end.
          - lemma w
              : forall (y : Ascii.String),
                  Menge.Sorted.test.member y
                    (Menge.Sorted.convert.from.list Ascii.String.compare
                      (List.map Attribute.alias (List.Cons &k0 &ks'))) = true ->
                  Menge.Sorted.test.member y
                    (aliases (Expression.Aggregate (List.Cons &k0 &ks') &gs &e')) = true.
            { intros y hy.
              modus aequans (Menge.Sorted.insertion.membership _ _ _), (disjoin _, &hy) |- g.
              ipso &g. }
            ipso
              (disjoin
                (&joined _ _ _ (&widened _ _ _ &w &hcu)
                  (&named _ &gs (Nat0.Fast.Positive Nat.Fast.Unity) (List.Cons &k0 &ks')
                    (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                      (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e')
                    &u &he)), _).
          - lemma hk
              : forall (k : Tuple),
                  Tuple.Covered
                    (Menge.Sorted.convert.from.list Ascii.String.compare
                      (List.map Attribute.alias (List.Cons &k0 &ks')))
                    (Tuple.project (List.Cons &k0 &ks') k)
                  \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
                       (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                         (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e')
                     = Nat0.Fast.Zero.
            { intro k.
              ipso (disjoin (&projected _ _ &k (&listed (List.Cons &k0 &ks'))), _). }
            ipso (disjoin _, (&pushed _ _ _ _ &hnu &hk)). }
        ipso (disjoin _, (&mapped _ _ (&pushed _ _ _ _ &hn &hu))).
  - intro t.
    match (&decided (aliases (Expression.Project &c &e')) &t) with | hc | hn end.
    + ipso (disjoin &hc, _).
    + lemma hk
        : forall (k : Tuple),
            Tuple.Covered (aliases (Expression.Project &c &e')) (Tuple.project &c k)
            \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
                 (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                   (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e')
               = Nat0.Fast.Zero.
      { intro k.
        ipso (disjoin (&projected _ _ &k (&listed &c)), _). }
      ipso (disjoin _, (&pushed _ _ _ _ &hn &hk)).
  - intro t.
    match (&IH &t) with | hc | hz end.
    + ipso (disjoin &hc, _).
    + ipso (disjoin _, (&mapped _ _ &hz)).
  - intro t.
    match (&IH1 &t) with | hc | hz end.
    + ipso (disjoin &hc, _).
    + ipso (disjoin _, (&scaled _ _ _ &hz)).
  - (* A left join adds the tuples of its left side that have no partner;
     * those are covered by the left side, so by the union. *)
    intro t.
    match (&decided (aliases (Expression.LeftJoin &a &b &e1 &e2)) &t) with | hc | hn end.
    + ipso (disjoin &hc, _).
    + match (&IH1 &t) with | hc1 | hz1 end.
      * lemma w
          : forall (y : Ascii.String),
              Menge.Sorted.test.member y (aliases &e1) = true ->
              Menge.Sorted.test.member y (aliases (Expression.LeftJoin &a &b &e1 &e2)) = true.
        { intros y hy.
          modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &hy, _) |- g.
          ipso &g. }
        ex (&hn (&widened _ _ _ &w &hc1)) quodlibet.
      * ipso
          (disjoin _,
            (&added _ _ _ (&scaled _ _ _ (&convolved _ _ _ _ _ &IH1 &IH2 &hn))
              (&scaled _ _ _ &hz1))).
Qed.

End aliases. (* Multiplicity.aliases *)

(* A relation below one that has the key [b] has the key [b] too: the
 * counts of its projection onto [b] are below those of the other, and a
 * count of at most one stays so. A filter, a semijoin and [Distinct] give
 * such a relation.
 *)
(* Multiplicity.domination *)
Theorem domination
  : forall (b : Menge.Sorted Attribute.compare) (m1 : Database.Relation.T Nat0.Fast)
      (m2 : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         Nat0.Fast.LessThanOrEqualTo
           (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1)
           (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2)) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b m2 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b m1.
Proof.
  intros b m1 m2 hle hk.
  (* The order of the fast naturals, carried from the unary ones. *)
  lemma bottom : forall (n : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo Nat0.Fast.Zero n.
  { intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.bottom _). }
  lemma accumulation
    : forall (x1 : Nat0.Fast) (x2 : Nat0.Fast) (y1 : Nat0.Fast) (y2 : Nat0.Fast),
        Nat0.Fast.LessThanOrEqualTo x1 y1 -> Nat0.Fast.LessThanOrEqualTo x2 y2 ->
        Nat0.Fast.LessThanOrEqualTo (Nat0.Fast.add x1 x2) (Nat0.Fast.add y1 y2).
  { intros x1 x2 y1 y2 h1 h2.
    mutatis mutandis in &h1, &h2 |- *.
    ipso (Nat0.addition.order.accumulation _ _ _ _ &h1 &h2). }
  lemma null
    : forall (n : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo n Nat0.Fast.Zero -> n = Nat0.Fast.Zero.
  { intros n h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | e | l end.
    - ipso &e.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | k e end.
      match (Nat0.Fast.addition.conicality _ _ &e) with | _ z end.
      ex &z quodlibet. }
  (* Two positive numbers never add up to one; the sum is moved to the
   * unary numbers, where it computes. *)
  lemma unit
    : forall (n : Nat0.Fast),
        Nat0.Fast.LessThanOrEqualTo n (Nat0.Fast.Positive Nat.Fast.Unity) ->
        n = Nat0.Fast.Zero \/ n = Nat0.Fast.Positive Nat.Fast.Unity.
  { intros n h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | e | l end.
    - ipso (disjoin _, &e).
    - match &n with | | p end.
      + ipso (disjoin (refl Nat0.Fast.Zero), _).
      + simpl Nat0.Fast.LessThan in &l.
        match &l with | k e end.
        mutatis mutandis in &e.
        match (Nat.Fast.convert.into.nat &p) with | | a end.
        * simpl in &e.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &e |- e'.
          simpl in &e'.
          ex &e' quodlibet.
        * simpl in &e.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &e |- e'.
          simpl in &e'.
          ex &e' quodlibet. }
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  lemma h1
    : Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Nat0.Fast.Positive Nat.Fast.Unity)
      = Nat0.Fast.Positive Nat.Fast.Unity.
  { ipso (refl _). }
  simpl Database.Relation.Key in &hk |- *.
  simpl Map.Sorted.Annotated.Coincident in &hk |- *.
  intro u.
  let proof mon
    := (@Map.Sorted.Annotated.pushing.forward.monotonicity _ _ _ _ _ _ Tuple.compare _ _
         Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
         Nat0.Fast.LessThanOrEqualTo (Tuple.project (Menge.Sorted.convert.into.list &b))
         &m1 &m2 &u (&bottom Nat0.Fast.Zero) &accumulation &hle).
  let proof k2 := &hk &u.
  leibniz
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &u
      (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
        (Tuple.project (Menge.Sorted.convert.into.list &b)) &m2)
      &h0)
    in &k2.
  leibniz
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &u
      (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
        (Tuple.project (Menge.Sorted.convert.into.list &b)) &m1)
      &h0)
    in |- *.
  (* The count of [u] in the projection of [m2] is its own indicator, so
   * zero or one; the count in the projection of [m1] is below it. *)
  simpl Support.indicator in &k2.
  match
    (Support.test Nat0.Fast.Zero
      (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &u
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &b)) &m2)))
  with | | end |- ht.
  - simpl Support.iverson in &k2.
    leibniz &k2 in &mon.
    match (&unit _ &mon) with | z | o end.
    + leibniz &z in |- *.
      ipso (symm &h0).
    + leibniz &o in |- *.
      ipso (symm &h1).
  - simpl Support.iverson in &k2.
    leibniz &k2 in &mon.
    leibniz (&null _ &mon) in |- *.
    ipso (symm &h0).
Qed.

(* A key [b] that lies inside the attributes [c] stays a key when [c] is
 * projected onto: projecting onto [b] afterwards reads the same values as
 * projecting onto [b] at once.
 *)
(* Multiplicity.projection *)
Theorem projection
  : forall (b : Menge.Sorted Attribute.compare) (c : List Attribute)
      (m : Database.Relation.T Nat0.Fast),
      Menge.Sorted.test.included b (Menge.Sorted.convert.from.list Attribute.compare c) = true ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b m ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project c) m).
Proof.
  intros b c m hb hk.
  (* Projecting onto attributes that a first projection kept reads the
   * same values as projecting the tuple itself. *)
  lemma restricted
    : forall (l1 : List Attribute) (l2 : List Attribute) (t : Tuple),
        (forall (x : Attribute), l1 contains_member x -> l2 contains_member x) ->
        Tuple.project l1 (Tuple.project l2 t) = Tuple.project l1 t.
  { intros l1 l2 t.
    match &l1 with | | x (l1' by IH) end per List.induction.
    - intros _.
      ipso (refl _).
    - intro hl.
      let proof f := Tuple.finding.projection &l2 &x &t (&hl &x (disjoin (refl &x), _)).
      lemma hl' : forall (y : Attribute), &l1' contains_member y -> &l2 contains_member y.
      { intros y hy.
        ipso (&hl &y (disjoin _, &hy)). }
      let proof r := &IH &hl'.
      lemma e
        : Product.introduction &x
            (match Tuple.find &x (Tuple.project &l2 &t) with
             | Some v => v
             | None => Value.Null
             end)
          = Product.introduction &x
              (match Tuple.find &x &t with | Some v => v | None => Value.Null end).
      { leibniz &f in |- *.
        ipso (refl _). }
      lemma g
        : List.Cons
            (Product.introduction &x
              (match Tuple.find &x (Tuple.project &l2 &t) with
               | Some v => v
               | None => Value.Null
               end))
            (Tuple.project &l1' (Tuple.project &l2 &t))
          = List.Cons
              (Product.introduction &x
                (match Tuple.find &x &t with | Some v => v | None => Value.Null end))
              (Tuple.project &l1' &t).
      { leibniz &e, &r in |- *.
        ipso (refl _). }
      ipso &g. }
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  lemma hsub
    : forall (x : Attribute),
        Menge.Sorted.convert.into.list &b contains_member x -> &c contains_member x.
  { intros x hx.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
    modus aequans (Menge.Sorted.inclusion.reflection _ _), &hb |- hi.
    let proof hc := &hi &x &hm.
    modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hc |- g.
    ipso &g. }
  lemma he
    : forall (k : Tuple),
        Tuple.project (Menge.Sorted.convert.into.list &b) (Tuple.project &c k)
        = Tuple.project (Menge.Sorted.convert.into.list &b) k
        \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k &m = Nat0.Fast.Zero.
  { intro k.
    ipso (disjoin (&restricted _ _ &k &hsub), _). }
  lemma same
    : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &b))
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project &c) &m))
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &b)) &m).
  { ipso
      (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _
        (@Map.Sorted.Annotated.pushing.forward.composition _ _ _ _ Tuple.compare _ _
          _ Tuple.compare _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (Tuple.project &c) (Tuple.project (Menge.Sorted.convert.into.list &b)) &m)
        (@Map.Sorted.Annotated.pushing.forward.extensionality _ _ _ _ _ _ Tuple.compare _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (k : Tuple) .
             Tuple.project (Menge.Sorted.convert.into.list &b) (Tuple.project &c k))
          (Tuple.project (Menge.Sorted.convert.into.list &b)) &m &he)). }
  simpl Database.Relation.Key in &hk |- *.
  ipso
    (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &same
      (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &hk
        (Map.Sorted.Annotated.mapping.congruence Nat0.Fast.Zero Nat0.Fast.Zero
          (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) _ _ &h0
          (Map.Sorted.Annotated.coincidence.symmetry Nat0.Fast.Zero _ _ &same)))).
Qed.

(* The indicator of a pushforward along [p] is a set, and it stays one
 * when pushed along [h], as long as [g] undoes [h] on every image of [p]:
 * then no two tuples that the set holds are sent to one. [Distinct] over a
 * projection, an aggregate and a renamed key all have this shape.
 *)
(* Multiplicity.inversion *)
Theorem inversion
  : forall (h : Tuple -> Tuple) (g : Tuple -> Tuple) (p : Tuple -> Tuple)
      (m : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         g (h (p t)) = p t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m = Nat0.Fast.Zero) ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare p m)))
        (Map.Sorted.Annotated.map
          (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h
            (Map.Sorted.Annotated.map
              (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
              (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare p m)))).
Proof.
  intros h g p m hp.
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  (* A map that coincides with the empty one sums to zero. *)
  lemma vanished
    : forall (w : Tuple -> Nat0.Fast) (n : Database.Relation.T Nat0.Fast),
        (forall (k : Tuple),
           Nat0.Fast.mul (w k) (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k n)
           = Nat0.Fast.Zero) ->
        Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul w n) = Nat0.Fast.Zero.
  { intros w n hw.
    lemma c
      : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul w n) (Map.Sorted.empty Tuple.compare).
    { simpl Map.Sorted.Annotated.Coincident in |- *.
      intro k.
      leibniz (Map.Sorted.Annotated.annotation.emptiness Tuple.compare Nat0.Fast.Zero &k) in |- *.
      let proof s1
        := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &w &k &n).
      leibniz &s1 in |- *.
      ipso (&hw &k). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &c)
      in |- *.
    ipso (Map.Sorted.Annotated.sum.emptiness Tuple.compare Nat0.Fast.add Nat0.Fast.Zero). }
  (* Every tuple that the inner set holds is an image of [p], where [g]
   * undoes [h]. *)
  lemma hu
    : forall (u : Tuple),
        &g (&h u) = u
        \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
             (Map.Sorted.Annotated.map
               (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
               (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &p &m))
           = Nat0.Fast.Zero.
  { intro u.
    match (Ordered.equal_to Tuple.compare (&g (&h &u)) &u) with | | end |- he.
    - ipso
        (disjoin
          (modus aequans
            (@Ordered.comparison.equality.reflection _ Tuple.compare _ _ (&g (&h &u)) &u), &he),
          _).
    - lemma z
        : Map.Sorted.Annotated.annotation Nat0.Fast.Zero &u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &p &m)
          = Nat0.Fast.Zero.
      { leibniz
          (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
            Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
            &p &m &u)
          in |- *.
        lemma each
          : forall (k : Tuple),
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare (&p k) &u))
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k &m) = Nat0.Fast.Zero.
        { intro k.
          match (&hp &k) with | hk | hz end.
          - match (Ordered.equal_to Tuple.compare (&p &k) &u) with | | end |- hq.
            + let proof pk
                := (modus aequans
                     (@Ordered.comparison.equality.reflection _ Tuple.compare _ _ (&p &k) &u),
                     &hq).
              leibniz &pk in &hk.
              leibniz
                (modus aequans
                  (@Ordered.comparison.equality.reflection _ Tuple.compare _ _ (&g (&h &u)) &u),
                  &hk)
                in &he.
              ex &he quodlibet.
            + match (Nat0.Fast.multiplication.annihilation
                      (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &k &m)) with | z _ end.
              ipso &z.
          - leibniz &hz in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Ordered.equal_to Tuple.compare (&p &k) &u))) with | _ z end.
            ipso &z. }
        ipso (&vanished _ &m &each). }
      let proof q
        := (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
             (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &u
             (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &p &m)
             &h0).
      leibniz &z, &h0 in &q.
      ipso (disjoin _, &q). }
  simpl Map.Sorted.Annotated.Coincident in |- *.
  intro u.
  let proof q
    := (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
         (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &u
         (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &h
           (Map.Sorted.Annotated.map
             (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
             (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &p &m)))
         &h0).
  leibniz &q in |- *.
  let proof iv
    := (@Map.Sorted.Annotated.pushing.forward.inversion _ _ _ _ _ _ Tuple.compare _ _
         Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
         &h &g
         (Map.Sorted.Annotated.map
           (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
           (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &p &m))
         &u &hu).
  leibniz &iv in |- *.
  match (Ordered.equal_to Tuple.compare (&h (&g &u)) &u) with | | end |- hq.
  - let proof r
      := (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
           (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) (&g &u)
           (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &p &m)
           &h0).
    leibniz &r in |- *.
    match
      (@Support.indicator.idempotence _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
        (Nat0.Fast.Positive Nat.Fast.Unity) _ _
        (Map.Sorted.Annotated.annotation Nat0.Fast.Zero (&g &u)
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &p &m)))
    with | i _ end.
    ipso (symm &i).
  - ipso (symm &h0).
Qed.

(* The key of a relation, named with the alias [r] that its records carry,
 * is a key of its scan at the alias [a]. On a record, renaming and then
 * projecting onto the key is projecting and then renaming, and the renaming
 * of a projection onto one attribute is undone by renaming back.
 *)
(* Multiplicity.renaming *)
Theorem renaming
  : forall (r : Ascii.String) (a : Ascii.String) (k : Ascii.String)
      (m : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         Tuple.Aliased r t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m = Nat0.Fast.Zero) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Menge.Sorted.insert (Product.introduction r k) (Menge.Sorted.empty Attribute.compare)) m ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Menge.Sorted.insert (Product.introduction a k) (Menge.Sorted.empty Attribute.compare))
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.set_alias a) m).
Proof.
  intros r a k m hal hk.
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  lemma he
    : forall (t : Tuple),
        Tuple.project (List.Cons (Product.introduction &a &k) List.Nil) (Tuple.set_alias &a t)
        = Tuple.set_alias &a (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil) t)
        \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t &m = Nat0.Fast.Zero.
  { intro t.
    match (&hal &t) with | ht | hz end.
    - lemma f
        : Tuple.find (Product.introduction &a &k) (Tuple.set_alias &a &t)
          = Tuple.find (Product.introduction &r &k) &t.
      { ipso (Tuple.finding.renaming &r &a (Product.introduction &r &k) &t (refl &r) &ht). }
      lemma g
        : List.Cons
            (Product.introduction (Product.introduction &a &k)
              (match Tuple.find (Product.introduction &a &k) (Tuple.set_alias &a &t) with
               | Some v => v
               | None => Value.Null
               end))
            List.Nil
          = List.Cons
              (Product.introduction (Product.introduction &a &k)
                (match Tuple.find (Product.introduction &r &k) &t with
                 | Some v => v
                 | None => Value.Null
                 end))
              List.Nil.
      { leibniz &f in |- *.
        ipso (refl _). }
      ipso (disjoin &g, _).
    - ipso (disjoin _, &hz). }
  lemma hp
    : forall (t : Tuple),
        Tuple.set_alias &r
          (Tuple.set_alias &a (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil) t))
        = Tuple.project (List.Cons (Product.introduction &r &k) List.Nil) t
        \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t &m = Nat0.Fast.Zero.
  { intro t.
    ipso (disjoin (refl _), _). }
  let proof inv
    := (inversion (Tuple.set_alias &a) (Tuple.set_alias &r)
         (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil)) &m &hp).
  lemma same
    : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (List.Cons (Product.introduction &a &k) List.Nil))
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.set_alias &a) &m))
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.set_alias &a)
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil)) &m))).
  { let proof c1
      := (@Map.Sorted.Annotated.pushing.forward.composition _ _ _ _ Tuple.compare _ _
           _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           (Tuple.set_alias &a) (Tuple.project (List.Cons (Product.introduction &a &k) List.Nil))
           &m).
    let proof c2
      := (@Map.Sorted.Annotated.pushing.forward.extensionality _ _ _ _ _ _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           (fun (t : Tuple) .
              Tuple.project (List.Cons (Product.introduction &a &k) List.Nil)
                (Tuple.set_alias &a t))
           (fun (t : Tuple) .
              Tuple.set_alias &a
                (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil) t))
           &m &he).
    let proof c3
      := (@Map.Sorted.Annotated.pushing.forward.composition _ _ _ _ Tuple.compare _ _
           _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil)) (Tuple.set_alias &a)
           &m).
    lemma hk'
      : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil)) &m)
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (List.Cons (Product.introduction &r &k) List.Nil)) &m)).
    { ipso &hk. }
    let proof c4
      := (@Map.Sorted.Annotated.pushing.forward.congruence _ _ _ _ _ _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero _ (Tuple.set_alias &a) _ _ &hk').
    ipso
      (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &c1
        (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &c2
          (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _
            (Map.Sorted.Annotated.coincidence.symmetry Nat0.Fast.Zero _ _ &c3) &c4))). }
  simpl Database.Relation.Key in |- *.
  ipso
    (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &same
      (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &inv
        (Map.Sorted.Annotated.mapping.congruence Nat0.Fast.Zero Nat0.Fast.Zero
          (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) _ _ &h0
          (Map.Sorted.Annotated.coincidence.symmetry Nat0.Fast.Zero _ _ &same)))).
Qed.

(* [Distinct] over a projection onto [c] has [c] as a key: projecting a
 * tuple of it onto the set of [c] and back onto [c] gives the tuple again.
 *)
(* Multiplicity.distinction *)
Theorem distinction
  : forall (c : List Attribute) (m : Database.Relation.T Nat0.Fast),
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Menge.Sorted.convert.from.list Attribute.compare c)
        (Map.Sorted.Annotated.map
          (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project c) m)).
Proof.
  intros c m.
  (* Projecting onto attributes that a first projection kept reads the
   * same values as projecting the tuple itself. *)
  lemma restricted
    : forall (l1 : List Attribute) (l2 : List Attribute) (t : Tuple),
        (forall (x : Attribute), l1 contains_member x -> l2 contains_member x) ->
        Tuple.project l1 (Tuple.project l2 t) = Tuple.project l1 t.
  { intros l1 l2 t.
    match &l1 with | | x (l1' by IH) end per List.induction.
    - intros _.
      ipso (refl _).
    - intro hl.
      let proof f := Tuple.finding.projection &l2 &x &t (&hl &x (disjoin (refl &x), _)).
      lemma hl' : forall (y : Attribute), &l1' contains_member y -> &l2 contains_member y.
      { intros y hy.
        ipso (&hl &y (disjoin _, &hy)). }
      let proof r := &IH &hl'.
      lemma e
        : Product.introduction &x
            (match Tuple.find &x (Tuple.project &l2 &t) with
             | Some v => v
             | None => Value.Null
             end)
          = Product.introduction &x
              (match Tuple.find &x &t with | Some v => v | None => Value.Null end).
      { leibniz &f in |- *.
        ipso (refl _). }
      lemma g
        : List.Cons
            (Product.introduction &x
              (match Tuple.find &x (Tuple.project &l2 &t) with
               | Some v => v
               | None => Value.Null
               end))
            (Tuple.project &l1' (Tuple.project &l2 &t))
          = List.Cons
              (Product.introduction &x
                (match Tuple.find &x &t with | Some v => v | None => Value.Null end))
              (Tuple.project &l1' &t).
      { leibniz &e, &r in |- *.
        ipso (refl _). }
      ipso &g. }
  (* The list of the set made of [c] holds the attributes of [c] and no
   * other. *)
  lemma forth
    : forall (x : Attribute),
        Menge.Sorted.convert.into.list (Menge.Sorted.convert.from.list Attribute.compare &c)
          contains_member x ->
        &c contains_member x.
  { intros x hx.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
    modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hm |- g.
    ipso &g. }
  lemma back
    : forall (x : Attribute),
        &c contains_member x ->
        Menge.Sorted.convert.into.list (Menge.Sorted.convert.from.list Attribute.compare &c)
          contains_member x.
  { intros x hx.
    modus aequans (Menge.Sorted.conversion.list.membership Attribute.compare _ _), &hx |- hm.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hm |- g.
    ipso &g. }
  lemma hp
    : forall (t : Tuple),
        Tuple.project &c
          (Tuple.project
            (Menge.Sorted.convert.into.list (Menge.Sorted.convert.from.list Attribute.compare &c))
            (Tuple.project &c t))
        = Tuple.project &c t
        \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t &m = Nat0.Fast.Zero.
  { intro t.
    leibniz (&restricted _ _ &t &forth) in |- *.
    leibniz (&restricted _ _ &t &back) in |- *.
    ipso (disjoin (refl _), _). }
  simpl Database.Relation.Key in |- *.
  ipso
    (inversion
      (Tuple.project
        (Menge.Sorted.convert.into.list (Menge.Sorted.convert.from.list Attribute.compare &c)))
      (Tuple.project &c) (Tuple.project &c) &m &hp).
Qed.

(* An aggregate has its grouping attributes as a key: each group occurs
 * once, its results after it. Without grouping attributes the result is
 * one tuple, and the key is the empty set.
 *)
(* Multiplicity.aggregation *)
Theorem aggregation
  : forall (ks : List Attribute) (gs : List Aggregator) (m : Database.Relation.T Nat0.Fast),
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Menge.Sorted.convert.from.list Attribute.compare ks) (Aggregation.evaluate ks gs m).
Proof.
  intros ks gs m.
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  lemma h1
    : Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Nat0.Fast.Positive Nat.Fast.Unity)
      = Nat0.Fast.Positive Nat.Fast.Unity.
  { ipso (refl _). }
  match &ks with | | k0 ks' end.
  - (* No grouping: the one tuple of the results, counted once. *)
    simpl Database.Relation.Key in |- *.
    simpl Map.Sorted.Annotated.Coincident in |- *.
    intro u.
    lemma sx
      : forall (k : Tuple),
          Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
            (Map.Sorted.Annotated.singleton Tuple.compare
              (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
              (Nat0.Fast.Positive Nat.Fast.Unity))
          = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
                k).
    { intro k.
      ipso
        (Map.Sorted.Annotated.singleton.specification Tuple.compare Nat0.Fast.Zero
          (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
          (Nat0.Fast.Positive Nat.Fast.Unity) &k). }
    lemma hg
      : forall (k : Tuple),
          Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil = k
          \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
               (Map.Sorted.Annotated.singleton Tuple.compare
                 (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
                 (Nat0.Fast.Positive Nat.Fast.Unity))
             = Nat0.Fast.Zero.
    { intro k.
      let proof s := &sx &k.
      match
        (Ordered.equal_to Tuple.compare
          (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil) &k)
      with | | end |- he.
      - ipso
          (disjoin
            (modus aequans
              (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
                &k),
              &he),
            _).
      - ipso (disjoin _, &s). }
    let proof iv
      := (@Map.Sorted.Annotated.pushing.forward.inversion _ _ _ _ _ _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           (Tuple.project
             (Menge.Sorted.convert.into.list
               (Menge.Sorted.convert.from.list Attribute.compare List.Nil)))
           (fun (_ : Tuple) .
              Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
           (Map.Sorted.Annotated.singleton Tuple.compare
             (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
             (Nat0.Fast.Positive Nat.Fast.Unity))
           &u &hg).
    let proof sq
      := (&sx (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)).
    leibniz
      (modus aequans
        (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
          (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
          (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)),
        (refl _))
      in &sq.
    (* The inversion law leaves the constant function applied; stated
     * reduced, so that the count of the one tuple can be put in. *)
    lemma iv'
      : Map.Sorted.Annotated.annotation Nat0.Fast.Zero &u
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project
              (Menge.Sorted.convert.into.list
                (Menge.Sorted.convert.from.list Attribute.compare List.Nil)))
            (Map.Sorted.Annotated.singleton Tuple.compare
              (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
              (Nat0.Fast.Positive Nat.Fast.Unity)))
        = Support.iverson Nat0.Fast.Zero
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
              (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
              (Map.Sorted.Annotated.singleton Tuple.compare
                (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
                (Nat0.Fast.Positive Nat.Fast.Unity)))
            (Ordered.equal_to Tuple.compare
              (Tuple.project
                (Menge.Sorted.convert.into.list
                  (Menge.Sorted.convert.from.list Attribute.compare List.Nil))
                (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil))
              &u).
    { ipso &iv. }
    leibniz &sq in &iv'.
    lemma g
      : Map.Sorted.Annotated.annotation Nat0.Fast.Zero &u
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project
              (Menge.Sorted.convert.into.list
                (Menge.Sorted.convert.from.list Attribute.compare List.Nil)))
            (Map.Sorted.Annotated.singleton Tuple.compare
              (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
              (Nat0.Fast.Positive Nat.Fast.Unity)))
        = Map.Sorted.Annotated.annotation Nat0.Fast.Zero &u
            (Map.Sorted.Annotated.map
              (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
              (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                (Tuple.project
                  (Menge.Sorted.convert.into.list
                    (Menge.Sorted.convert.from.list Attribute.compare List.Nil)))
                (Map.Sorted.Annotated.singleton Tuple.compare
                  (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
                  (Nat0.Fast.Positive Nat.Fast.Unity)))).
    { leibniz
        (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
          (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &u
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project
              (Menge.Sorted.convert.into.list
                (Menge.Sorted.convert.from.list Attribute.compare List.Nil)))
            (Map.Sorted.Annotated.singleton Tuple.compare
              (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil)
              (Nat0.Fast.Positive Nat.Fast.Unity)))
          &h0)
        in |- *.
      leibniz &iv' in |- *.
      match
        (Ordered.equal_to Tuple.compare
          (Tuple.project
            (Menge.Sorted.convert.into.list
              (Menge.Sorted.convert.from.list Attribute.compare List.Nil))
            (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs List.Nil &m List.Nil))
          &u)
      with | | end |- hq.
      - ipso (symm &h1).
      - ipso (symm &h0). }
    ipso &g.
  - (* Grouping: each group once, with its results after it. Projecting a
     * group with its results onto the grouping attributes gives back the
     * group, from which the results are computed again. *)
    lemma agreeing
      : forall (l : List Attribute) (t1 : Tuple) (t2 : Tuple),
          (forall (x : Attribute),
             l contains_member x ->
             (match Tuple.find x t1 with | Some v => v | None => Value.Null end)
             = (match Tuple.find x t2 with | Some v => v | None => Value.Null end)) ->
          Tuple.project l t1 = Tuple.project l t2.
    { intros l t1 t2.
      match &l with | | x (l' by IH) end per List.induction.
      - intros _.
        ipso (refl _).
      - intro hl.
        lemma hl'
          : forall (y : Attribute),
              &l' contains_member y ->
              (match Tuple.find y &t1 with | Some v => v | None => Value.Null end)
              = (match Tuple.find y &t2 with | Some v => v | None => Value.Null end).
        { intros y hy.
          ipso (&hl &y (disjoin _, &hy)). }
        let proof r := &IH &hl'.
        let proof e := &hl &x (disjoin (refl &x), _).
        lemma g
          : List.Cons
              (Product.introduction &x
                (match Tuple.find &x &t1 with | Some v => v | None => Value.Null end))
              (Tuple.project &l' &t1)
            = List.Cons
                (Product.introduction &x
                  (match Tuple.find &x &t2 with | Some v => v | None => Value.Null end))
                (Tuple.project &l' &t2).
        { leibniz &e, &r in |- *.
          ipso (refl _). }
        ipso &g. }
    lemma prefixed
      : forall (x : Attribute) (u : Tuple) (w : Tuple) (v : Value),
          Tuple.find x u = Some v -> Tuple.find x (u ++ w)%list = Some v.
    { intros x u w v.
      match &u with | | q (u' by IH) end per List.induction.
      - intro h.
        simpl Tuple.find in &h.
        simpl in &h.
        ex &h quodlibet.
      - intro h.
        match &q with | y z end.
        simpl Tuple.find in &h |- *.
        simpl in &h |- *.
        match
          (Product.equal_to
            (Ordered.equal_to Ascii.String.compare, Ordered.equal_to Ascii.String.compare)%prod
            &y &x)
        with | | end |- e1.
        + ipso &h.
        + ipso (&IH &h). }
    lemma forth
      : forall (x : Attribute),
          Menge.Sorted.convert.into.list
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks'))
            contains_member x ->
          List.Cons &k0 &ks' contains_member x.
    { intros x hx.
      modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
      modus aequans (Menge.Sorted.conversion.list.membership _ _ _), &hm |- g.
      ipso &g. }
    lemma back
      : forall (x : Attribute),
          List.Cons &k0 &ks' contains_member x ->
          Menge.Sorted.convert.into.list
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks'))
            contains_member x.
    { intros x hx.
      modus aequans (Menge.Sorted.conversion.list.membership Attribute.compare _ _), &hx |- hm.
      modus aequans (Menge.Sorted.conversion.membership _ _), &hm |- g.
      ipso &g. }
    lemma hp
      : forall (t : Tuple),
          (Tuple.project (List.Cons &k0 &ks')
             (Tuple.project
               (Menge.Sorted.convert.into.list
                 (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks')))
               (Tuple.project (List.Cons &k0 &ks') t
                ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                     (List.Cons &k0 &ks') &m (Tuple.project (List.Cons &k0 &ks') t)))
           ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs (List.Cons &k0 &ks') &m
                (Tuple.project (List.Cons &k0 &ks')
                  (Tuple.project
                    (Menge.Sorted.convert.into.list
                      (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks')))
                    (Tuple.project (List.Cons &k0 &ks') t
                     ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                          (List.Cons &k0 &ks') &m (Tuple.project (List.Cons &k0 &ks') t)))))%list
          = (Tuple.project (List.Cons &k0 &ks') t
             ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs (List.Cons &k0 &ks') &m
                  (Tuple.project (List.Cons &k0 &ks') t))%list
          \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t &m = Nat0.Fast.Zero.
    { intro t.
      (* The results after the group do not change what the key attributes
       * read, since the group gives each of them a value first. *)
      lemma e1
        : Tuple.project
            (Menge.Sorted.convert.into.list
              (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks')))
            (Tuple.project (List.Cons &k0 &ks') &t
             ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                  (List.Cons &k0 &ks') &m (Tuple.project (List.Cons &k0 &ks') &t))%list
          = Tuple.project
              (Menge.Sorted.convert.into.list
                (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks')))
              &t.
      { lemma v
          : forall (x : Attribute),
              Menge.Sorted.convert.into.list
                (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks'))
                contains_member x ->
              (match
                 Tuple.find x
                   (Tuple.project (List.Cons &k0 &ks') &t
                    ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                         (List.Cons &k0 &ks') &m (Tuple.project (List.Cons &k0 &ks') &t))%list
               with
               | Some v => v
               | None => Value.Null
               end)
              = (match Tuple.find x &t with | Some v => v | None => Value.Null end).
        { intros x hx.
          let proof f := Tuple.finding.projection (List.Cons &k0 &ks') &x &t (&forth &x &hx).
          leibniz
            (&prefixed _ _
              (Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                (List.Cons &k0 &ks') &m (Tuple.project (List.Cons &k0 &ks') &t))
              _ &f)
            in |- *.
          ipso (refl _). }
        ipso (&agreeing _ _ _ &v). }
      lemma e2
        : Tuple.project (List.Cons &k0 &ks')
            (Tuple.project
              (Menge.Sorted.convert.into.list
                (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks')))
              &t)
          = Tuple.project (List.Cons &k0 &ks') &t.
      { lemma v
          : forall (x : Attribute),
              List.Cons &k0 &ks' contains_member x ->
              (match
                 Tuple.find x
                   (Tuple.project
                     (Menge.Sorted.convert.into.list
                       (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks')))
                     &t)
               with
               | Some v => v
               | None => Value.Null
               end)
              = (match Tuple.find x &t with | Some v => v | None => Value.Null end).
        { intros x hx.
          leibniz (Tuple.finding.projection _ &x &t (&back &x &hx)) in |- *.
          ipso (refl _). }
        ipso (&agreeing _ _ _ &v). }
      leibniz &e1, &e2 in |- *.
      ipso (disjoin (refl _), _). }
    let proof c1
      := (@Map.Sorted.Annotated.pushing.forward.composition _ _ _ _ Tuple.compare _ _
           _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           (Tuple.project (List.Cons &k0 &ks'))
           (fun (u : Tuple) .
              (u ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                      (List.Cons &k0 &ks') &m u)%list)
           &m).
    let proof c2
      := (Map.Sorted.Annotated.mapping.congruence Nat0.Fast.Zero Nat0.Fast.Zero
           (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) _ _ &h0 &c1).
    let proof c3
      := (@Map.Sorted.Annotated.pushing.forward.congruence _ _ _ _ _ _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero _
           (Tuple.project
             (Menge.Sorted.convert.into.list
               (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks'))))
           _ _ &c2).
    let proof inv
      := (inversion
           (Tuple.project
             (Menge.Sorted.convert.into.list
               (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &k0 &ks'))))
           (fun (w : Tuple) .
              (Tuple.project (List.Cons &k0 &ks') w
               ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                    (List.Cons &k0 &ks') &m (Tuple.project (List.Cons &k0 &ks') w))%list)
           (fun (t : Tuple) .
              (Tuple.project (List.Cons &k0 &ks') t
               ++ Aggregation.results (Nat0.Fast.Positive Nat.Fast.Unity) &gs
                    (List.Cons &k0 &ks') &m (Tuple.project (List.Cons &k0 &ks') t))%list)
           &m &hp).
    simpl Database.Relation.Key in |- *.
    ipso
      (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &c3
        (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _ &inv
          (Map.Sorted.Annotated.mapping.congruence Nat0.Fast.Zero Nat0.Fast.Zero
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) _ _ &h0
            (Map.Sorted.Annotated.coincidence.symmetry Nat0.Fast.Zero _ _ &c3)))).
Qed.

End Multiplicity. (* Multiplicity *)

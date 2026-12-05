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

End Multiplicity. (* Multiplicity *)

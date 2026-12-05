(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.
From Clearwater Require Import Signature.
From Clearwater Require Import Expression.
From Clearwater Require Import Database.
From Clearwater Require Import Aggregation.

Local Open Scope principia_container_scope.

(* The second property: a query counts each key of its grain at most once
 * within a group. This file holds the keys that an expression keeps, the
 * separation of the two sides of a join that the rules for keys need, and
 * the theorem that the property holds where the grain and the grouping
 * attributes hold a key, or where every aggregate is [MIN] or [MAX].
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

(* The weighted sum of a convolution as an iterated sum, the left side
 * outer: each pair of a tuple of [m1] and a tuple of [m2] adds the weight
 * [f] of their combination under [h] times the two counts. Proved by
 * induction over the fold that [convolve] is, each step [sum.weighting].
 *)
(* Multiplicity.weighting *)
Theorem weighting
  : forall (f : Tuple -> Nat0.Fast) (h : Tuple -> Tuple -> Tuple)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
        (Map.Sorted.Annotated.scale Nat0.Fast.mul f
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul Tuple.compare
            h m1 m2))
      = List.summation Nat0.Fast.add Nat0.Fast.Zero
          (fun (p1 : Product Tuple Nat0.Fast) .
            List.summation Nat0.Fast.add Nat0.Fast.Zero
              (fun (p2 : Product Tuple Nat0.Fast) .
                Nat0.Fast.mul (f (h (Product.first p1) (Product.first p2)))
                  (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
              (Map.Sorted.convert.into.list m2))
          (Map.Sorted.convert.into.list m1).
Proof.
  intros f h m1 m2.
  lemma general
    : forall (l : List (Product Tuple Nat0.Fast)) (acc : Database.Relation.T Nat0.Fast),
        Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul &f
            (List.fold.left
              (fun (acc0 : Database.Relation.T Nat0.Fast) (p : Product Tuple Nat0.Fast) .
                Map.Sorted.Annotated.accumulate Nat0.Fast.add Nat0.Fast.Zero
                  (&h (Product.first p))
                  (fun (_ : Tuple) (b : Nat0.Fast) . Nat0.Fast.mul (Product.second p) b)
                  &m2 acc0)
              acc l))
        = Nat0.Fast.add
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul &f acc))
            (List.summation Nat0.Fast.add Nat0.Fast.Zero
              (fun (p1 : Product Tuple Nat0.Fast) .
                List.summation Nat0.Fast.add Nat0.Fast.Zero
                  (fun (p2 : Product Tuple Nat0.Fast) .
                    Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
                      (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
                  (Map.Sorted.convert.into.list &m2))
              l).
  { intro l.
    match &l with | | p (l' by IH) end per List.induction.
    - intro acc.
      match (Nat0.Fast.addition.identity
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul &f &acc))) with | _ r end.
      ipso (symm &r).
    - intro acc.
      let proof e1
        := (&IH
             (Map.Sorted.Annotated.accumulate Nat0.Fast.add Nat0.Fast.Zero
               (&h (Product.first &p))
               (fun (_ : Tuple) (b : Nat0.Fast) . Nat0.Fast.mul (Product.second &p) b)
               &m2 &acc)).
      let proof e2
        := (@Map.Sorted.Annotated.sum.weighting _ _ _ _ _ Tuple.compare _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &f (&h (Product.first &p))
             (fun (_ : Tuple) (b : Nat0.Fast) . Nat0.Fast.mul (Product.second &p) b)
             &m2 &acc).
      lemma e3
        : Nat0.Fast.add
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul &f
                (Map.Sorted.Annotated.accumulate Nat0.Fast.add Nat0.Fast.Zero
                  (&h (Product.first &p))
                  (fun (_ : Tuple) (b : Nat0.Fast) . Nat0.Fast.mul (Product.second &p) b)
                  &m2 &acc)))
            (List.summation Nat0.Fast.add Nat0.Fast.Zero
              (fun (p1 : Product Tuple Nat0.Fast) .
                List.summation Nat0.Fast.add Nat0.Fast.Zero
                  (fun (p2 : Product Tuple Nat0.Fast) .
                    Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
                      (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
                  (Map.Sorted.convert.into.list &m2))
              &l')
          = Nat0.Fast.add
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul &f &acc))
              (List.summation Nat0.Fast.add Nat0.Fast.Zero
                (fun (p1 : Product Tuple Nat0.Fast) .
                  List.summation Nat0.Fast.add Nat0.Fast.Zero
                    (fun (p2 : Product Tuple Nat0.Fast) .
                      Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
                        (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
                    (Map.Sorted.convert.into.list &m2))
                (List.Cons &p &l')).
      { leibniz &e2 in |- *.
        ipso
          (Nat0.Fast.addition.associativity
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul &f &acc))
            _ _). }
      ipso (trans &e1, &e3).
  }
  lemma z
    : Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
        (Map.Sorted.Annotated.scale Nat0.Fast.mul &f (Map.Sorted.empty Tuple.compare))
      = Nat0.Fast.Zero.
  { ipso (refl _). }
  let proof g := &general (Map.Sorted.convert.into.list &m1) (Map.Sorted.empty Tuple.compare).
  leibniz &z in &g.
  match (Nat0.Fast.addition.identity
          (List.summation Nat0.Fast.add Nat0.Fast.Zero
            (fun (p1 : Product Tuple Nat0.Fast) .
              List.summation Nat0.Fast.add Nat0.Fast.Zero
                (fun (p2 : Product Tuple Nat0.Fast) .
                  Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
                    (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
                (Map.Sorted.convert.into.list &m2))
            (Map.Sorted.convert.into.list &m1))) with | l _ end.
  leibniz &l in &g.
  ipso &g.
Qed.

Module weighting. (* Multiplicity.weighting *)

(* The weighted sum of a convolution, summed over its left side: each tuple
 * of [m1] weighs, times its count, the weighted sum of [m2] under its
 * combinations with that tuple.
 *)
(* Multiplicity.weighting.left *)
Theorem left
  : forall (f : Tuple -> Nat0.Fast) (h : Tuple -> Tuple -> Tuple)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
        (Map.Sorted.Annotated.scale Nat0.Fast.mul f
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul Tuple.compare
            h m1 m2))
      = Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t1 : Tuple) .
              Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t2 : Tuple) . f (h t1 t2)) m2))
            m1).
Proof.
  intros f h m1 m2.
  leibniz (weighting &f &h &m1 &m2) in |- *.
  leibniz
    (Map.Sorted.Annotated.sum.scaling (plus := Nat0.Fast.add) Nat0.Fast.mul
      (fun (t1 : Tuple) .
        Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t2 : Tuple) . &f (&h t1 t2)) &m2))
      &m1)
    in |- *.
  lemma inner
    : forall (p1 : Product Tuple Nat0.Fast),
        List.summation Nat0.Fast.add Nat0.Fast.Zero
          (fun (p2 : Product Tuple Nat0.Fast) .
            Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
              (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
          (Map.Sorted.convert.into.list &m2)
        = Nat0.Fast.mul
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t2 : Tuple) . &f (&h (Product.first p1) t2)) &m2))
            (Product.second p1).
  { intro p1.
    leibniz
      (Map.Sorted.Annotated.sum.scaling (plus := Nat0.Fast.add) Nat0.Fast.mul
        (fun (t2 : Tuple) . &f (&h (Product.first p1) t2)) &m2)
      in |- *.
    lemma each
      : forall (p2 : Product Tuple Nat0.Fast),
          Map.Sorted.convert.into.list &m2 contains_member p2 ->
          Nat0.Fast.mul (&f (&h (Product.first &p1) (Product.first p2)))
            (Nat0.Fast.mul (Product.second &p1) (Product.second p2))
          = Nat0.Fast.mul
              (Nat0.Fast.mul (&f (&h (Product.first &p1) (Product.first p2))) (Product.second p2))
              (Product.second &p1).
    { intros p2 _.
      leibniz
        (Nat0.Fast.multiplication.commutativity (Product.second &p1) (Product.second p2))
        in |- *.
      ipso (symm (Nat0.Fast.multiplication.associativity _ _ _)). }
    leibniz (List.summation.extensionality Nat0.Fast.add Nat0.Fast.Zero _ _ _ &each) in |- *.
    ipso
      (@List.summation.homogeneity.right _ _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
        (Nat0.Fast.Positive Nat.Fast.Unity) _ (Product.second &p1)
        (fun (p2 : Product Tuple Nat0.Fast) .
          Nat0.Fast.mul (&f (&h (Product.first &p1) (Product.first p2))) (Product.second p2))
        (Map.Sorted.convert.into.list &m2)). }
  ipso (List.summation.extensionality Nat0.Fast.add Nat0.Fast.Zero _ _ _
          (fun (p1 : Product Tuple Nat0.Fast) (_ : Map.Sorted.convert.into.list &m1 contains_member p1) .
             &inner p1)).
Qed.

(* The weighted sum of a convolution, summed over its right side: each
 * tuple of [m2] weighs, times its count, the weighted sum of [m1] under
 * its combinations with that tuple. The iterated sum of [weighting] is
 * summed in the other order.
 *)
(* Multiplicity.weighting.right *)
Theorem right
  : forall (f : Tuple -> Nat0.Fast) (h : Tuple -> Tuple -> Tuple)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
        (Map.Sorted.Annotated.scale Nat0.Fast.mul f
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul Tuple.compare
            h m1 m2))
      = Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t2 : Tuple) .
              Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t1 : Tuple) . f (h t1 t2)) m1))
            m2).
Proof.
  intros f h m1 m2.
  leibniz (weighting &f &h &m1 &m2) in |- *.
  lemma sw
    : List.summation Nat0.Fast.add Nat0.Fast.Zero
        (fun (p1 : Product Tuple Nat0.Fast) .
          List.summation Nat0.Fast.add Nat0.Fast.Zero
            (fun (p2 : Product Tuple Nat0.Fast) .
              Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
                (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
            (Map.Sorted.convert.into.list &m2))
        (Map.Sorted.convert.into.list &m1)
      = List.summation Nat0.Fast.add Nat0.Fast.Zero
          (fun (p2 : Product Tuple Nat0.Fast) .
            List.summation Nat0.Fast.add Nat0.Fast.Zero
              (fun (p1 : Product Tuple Nat0.Fast) .
                Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
                  (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
              (Map.Sorted.convert.into.list &m1))
          (Map.Sorted.convert.into.list &m2).
  { ipso
      (@List.summation.interchange _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
        (fun (p1 : Product Tuple Nat0.Fast) (p2 : Product Tuple Nat0.Fast) .
          Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
            (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
        (Map.Sorted.convert.into.list &m1) (Map.Sorted.convert.into.list &m2)). }
  leibniz &sw in |- *.
  leibniz
    (Map.Sorted.Annotated.sum.scaling (plus := Nat0.Fast.add) Nat0.Fast.mul
      (fun (t2 : Tuple) .
        Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t1 : Tuple) . &f (&h t1 t2)) &m1))
      &m2)
    in |- *.
  lemma inner
    : forall (p2 : Product Tuple Nat0.Fast),
        List.summation Nat0.Fast.add Nat0.Fast.Zero
          (fun (p1 : Product Tuple Nat0.Fast) .
            Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first p2)))
              (Nat0.Fast.mul (Product.second p1) (Product.second p2)))
          (Map.Sorted.convert.into.list &m1)
        = Nat0.Fast.mul
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t1 : Tuple) . &f (&h t1 (Product.first p2))) &m1))
            (Product.second p2).
  { intro p2.
    leibniz
      (Map.Sorted.Annotated.sum.scaling (plus := Nat0.Fast.add) Nat0.Fast.mul
        (fun (t1 : Tuple) . &f (&h t1 (Product.first p2))) &m1)
      in |- *.
    lemma each
      : forall (p1 : Product Tuple Nat0.Fast),
          Map.Sorted.convert.into.list &m1 contains_member p1 ->
          Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first &p2)))
            (Nat0.Fast.mul (Product.second p1) (Product.second &p2))
          = Nat0.Fast.mul
              (Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first &p2))) (Product.second p1))
              (Product.second &p2).
    { intros p1 _.
      ipso (symm (Nat0.Fast.multiplication.associativity _ _ _)). }
    leibniz (List.summation.extensionality Nat0.Fast.add Nat0.Fast.Zero _ _ _ &each) in |- *.
    ipso
      (@List.summation.homogeneity.right _ _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
        (Nat0.Fast.Positive Nat.Fast.Unity) _ (Product.second &p2)
        (fun (p1 : Product Tuple Nat0.Fast) .
          Nat0.Fast.mul (&f (&h (Product.first p1) (Product.first &p2))) (Product.second p1))
        (Map.Sorted.convert.into.list &m1)). }
  ipso (List.summation.extensionality Nat0.Fast.add Nat0.Fast.Zero _ _ _
          (fun (p2 : Product Tuple Nat0.Fast) (_ : Map.Sorted.convert.into.list &m2 contains_member p2) .
             &inner p2)).
Qed.

End weighting. (* Multiplicity.weighting *)

(* A relation [n] has the key [b] when every count of its projection onto
 * [b], at [u], is at most the count at [g u] of the projection onto [c] of
 * a relation [m] that has the key [c]: a count of at most one stays so.
 *)
(* Multiplicity.bounding *)
Theorem bounding
  : forall (b : Menge.Sorted Attribute.compare) (n : Database.Relation.T Nat0.Fast)
      (c : Menge.Sorted Attribute.compare) (m : Database.Relation.T Nat0.Fast) (g : Tuple -> Tuple),
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) c m ->
      (forall (u : Tuple),
         Nat0.Fast.LessThanOrEqualTo
           (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
             (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
               (Tuple.project (Menge.Sorted.convert.into.list b)) n))
           (Map.Sorted.Annotated.annotation Nat0.Fast.Zero (g u)
             (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
               (Tuple.project (Menge.Sorted.convert.into.list c)) m))) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b n.
Proof.
  intros b n c m g hk hle.
  lemma null
    : forall (k : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo k Nat0.Fast.Zero -> k = Nat0.Fast.Zero.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | e | l end.
    - ipso &e.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | j e end.
      match (Nat0.Fast.addition.conicality _ _ &e) with | _ z end.
      ex &z quodlibet. }
  lemma unit
    : forall (k : Nat0.Fast),
        Nat0.Fast.LessThanOrEqualTo k (Nat0.Fast.Positive Nat.Fast.Unity) ->
        k = Nat0.Fast.Zero \/ k = Nat0.Fast.Positive Nat.Fast.Unity.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | e | l end.
    - ipso (disjoin _, &e).
    - match &k with | | p end.
      + ipso (disjoin (refl Nat0.Fast.Zero), _).
      + simpl Nat0.Fast.LessThan in &l.
        match &l with | j e end.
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
  let proof mon := &hle &u.
  let proof k2 := &hk (&g &u).
  leibniz
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) (&g &u)
      (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
        (Tuple.project (Menge.Sorted.convert.into.list &c)) &m)
      &h0)
    in &k2.
  leibniz
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &u
      (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
        (Tuple.project (Menge.Sorted.convert.into.list &b)) &n)
      &h0)
    in |- *.
  simpl Support.indicator in &k2.
  match
    (Support.test Nat0.Fast.Zero
      (Map.Sorted.Annotated.annotation Nat0.Fast.Zero (&g &u)
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &c)) &m)))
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

Module marginalization. (* Multiplicity.marginalization *)

(* A bound on each tuple of the left side bounds a join. When every tuple
 * of [m1] that it holds weighs, by the weighted sum under [f] of its
 * concatenations with [m2] plus its own weight [e], at most one where [q]
 * holds of it and zero elsewhere, then the weighted sum of the join under
 * [f] plus that of [m1] under [e] is at most the count of [m1] where [q]
 * holds: each tuple of [m1] adds its bound times its count.
 *)
(* Multiplicity.marginalization.left *)
Theorem left
  : forall (f : Tuple -> Nat0.Fast) (e : Tuple -> Nat0.Fast) (q : Tuple -> Bool)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      (forall (t1 : Tuple),
         Nat0.Fast.LessThanOrEqualTo
           (Nat0.Fast.add
             (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
               (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t2 : Tuple) . f (t1 ++ t2)%list) m2))
             (e t1))
           (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (q t1))
         \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1 m1 = Nat0.Fast.Zero) ->
      Nat0.Fast.LessThanOrEqualTo
        (Nat0.Fast.add
          (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul f
              (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2)))
          (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul e m1)))
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t1 : Tuple) .
              Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (q t1))
            m1)).
Proof.
  intros f e q m1 m2 hb.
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
    : forall (k : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo k Nat0.Fast.Zero -> k = Nat0.Fast.Zero.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso &z.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | j z end.
      match (Nat0.Fast.addition.conicality _ _ &z) with | _ w end.
      ex &w quodlibet. }
  lemma unit
    : forall (k : Nat0.Fast),
        Nat0.Fast.LessThanOrEqualTo k (Nat0.Fast.Positive Nat.Fast.Unity) ->
        k = Nat0.Fast.Zero \/ k = Nat0.Fast.Positive Nat.Fast.Unity.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso (disjoin _, &z).
    - match &k with | | p end.
      + ipso (disjoin (refl Nat0.Fast.Zero), _).
      + simpl Nat0.Fast.LessThan in &l.
        match &l with | j z end.
        mutatis mutandis in &z.
        match (Nat.Fast.convert.into.nat &p) with | | a end.
        * simpl in &z.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &z |- z'.
          simpl in &z'.
          ex &z' quodlibet.
        * simpl in &z.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &z |- z'.
          simpl in &z'.
          ex &z' quodlibet. }
  (* Each left tuple counts its bound times its count, below its indicator
   * times its count. *)
  leibniz (weighting.left &f (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2) in |- *.
  lemma sb
    : forall (k : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
            (Map.Sorted.Annotated.add Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t1 : Tuple) .
                  Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) . &f (t1 ++ t2)%list) &m2))
                &m1)
              (Map.Sorted.Annotated.scale Nat0.Fast.mul &e &m1)))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t1 : Tuple) .
                Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&q t1))
              &m1)).
  { intro k.
    leibniz
      (@Map.Sorted.Annotated.addition.specification _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (fun (t1 : Tuple) .
            Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t2 : Tuple) . &f (t1 ++ t2)%list) &m2))
          &m1)
        (Map.Sorted.Annotated.scale Nat0.Fast.mul &e &m1) &k)
      in |- *.
    leibniz
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t1 : Tuple) .
          Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t2 : Tuple) . &f (t1 ++ t2)%list) &m2))
        &k &m1),
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        &e &k &m1),
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t1 : Tuple) .
          Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&q t1))
        &k &m1)
      in |- *.
    (* A sum below a value of zero or one keeps that order once both are
     * multiplied by the count. *)
    lemma weighed
      : forall (y : Nat0.Fast) (z : Nat0.Fast) (b : Bool) (a : Nat0.Fast),
          Nat0.Fast.LessThanOrEqualTo (Nat0.Fast.add y z)
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b) ->
          Nat0.Fast.LessThanOrEqualTo
            (Nat0.Fast.add (Nat0.Fast.mul y a) (Nat0.Fast.mul z a))
            (Nat0.Fast.mul (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b) a).
    { intros y z b a h.
      lemma d : Nat0.Fast.add (Nat0.Fast.mul y a) (Nat0.Fast.mul z a)
                = Nat0.Fast.mul (Nat0.Fast.add y z) a.
      { match (Nat0.Fast.multiplication.distributivity.over.addition &a &y &z) with | _ r end.
        ipso (symm &r). }
      leibniz &d in |- *.
      match &b with | | end.
      - simpl Support.iverson in &h |- *.
        match (&unit _ &h) with | z0 | o end.
        + leibniz &z0 in |- *.
          match (Nat0.Fast.multiplication.annihilation &a) with | w _ end.
          leibniz &w in |- *.
          ipso (&bottom _).
        + leibniz &o in |- *.
          ipso (Closure.Reflexive.reflexivity _).
      - simpl Support.iverson in &h |- *.
        leibniz (&null _ &h) in |- *.
        ipso (Closure.Reflexive.reflexivity _). }
    match (&hb &k) with | hle | hz end.
    - ipso (&weighed _ _ _ _ &hle).
    - leibniz &hz in |- *.
      match (Nat0.Fast.multiplication.annihilation
              ((fun (t1 : Tuple) .
                  Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) . &f (t1 ++ t2)%list) &m2))
                &k)) with | _ w1 end.
      match (Nat0.Fast.multiplication.annihilation (&e &k)) with | _ w2 end.
      leibniz &w1, &w2 in |- *.
      ipso (&bottom _). }
  lemma fin
    : Nat0.Fast.LessThanOrEqualTo
        (Nat0.Fast.add
          (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t1 : Tuple) .
                Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                  (Map.Sorted.Annotated.scale Nat0.Fast.mul
                    (fun (t2 : Tuple) . &f (t1 ++ t2)%list) &m2))
              &m1))
          (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul &e &m1)))
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t1 : Tuple) .
              Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&q t1))
            &m1)).
  { leibniz
      (symm
        (@Map.Sorted.Annotated.sum.additivity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t1 : Tuple) .
              Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) . &f (t1 ++ t2)%list) &m2))
            &m1)
          (Map.Sorted.Annotated.scale Nat0.Fast.mul &e &m1)))
      in |- *.
    ipso
      (@Map.Sorted.Annotated.sum.monotonicity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
        Nat0.Fast.LessThanOrEqualTo _ _ (&bottom Nat0.Fast.Zero) &accumulation &sb). }
  ipso &fin.
Qed.

(* A bound on each tuple of the right side bounds a join. When every tuple
 * of [m2] that it holds weighs, by the weighted sum under [f] of the
 * concatenations of [m1] with it, at most one where [q] holds of it and
 * zero elsewhere, then the weighted sum of the join under [f] is at most
 * the count of [m2] where [q] holds.
 *)
(* Multiplicity.marginalization.right *)
Theorem right
  : forall (f : Tuple -> Nat0.Fast) (q : Tuple -> Bool)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      (forall (t2 : Tuple),
         Nat0.Fast.LessThanOrEqualTo
           (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
             (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t1 : Tuple) . f (t1 ++ t2)%list) m1))
           (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (q t2))
         \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 m2 = Nat0.Fast.Zero) ->
      Nat0.Fast.LessThanOrEqualTo
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul f
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2)))
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t2 : Tuple) .
              Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (q t2))
            m2)).
Proof.
  intros f q m1 m2 hb.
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
    : forall (k : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo k Nat0.Fast.Zero -> k = Nat0.Fast.Zero.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso &z.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | j z end.
      match (Nat0.Fast.addition.conicality _ _ &z) with | _ w end.
      ex &w quodlibet. }
  lemma unit
    : forall (k : Nat0.Fast),
        Nat0.Fast.LessThanOrEqualTo k (Nat0.Fast.Positive Nat.Fast.Unity) ->
        k = Nat0.Fast.Zero \/ k = Nat0.Fast.Positive Nat.Fast.Unity.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso (disjoin _, &z).
    - match &k with | | p end.
      + ipso (disjoin (refl Nat0.Fast.Zero), _).
      + simpl Nat0.Fast.LessThan in &l.
        match &l with | j z end.
        mutatis mutandis in &z.
        match (Nat.Fast.convert.into.nat &p) with | | a end.
        * simpl in &z.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &z |- z'.
          simpl in &z'.
          ex &z' quodlibet.
        * simpl in &z.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &z |- z'.
          simpl in &z'.
          ex &z' quodlibet. }
  lemma weighed
    : forall (y : Nat0.Fast) (b : Bool) (a : Nat0.Fast),
        Nat0.Fast.LessThanOrEqualTo y
          (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b) ->
        Nat0.Fast.LessThanOrEqualTo (Nat0.Fast.mul y a)
          (Nat0.Fast.mul (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b) a).
  { intros y b a h.
    match &b with | | end.
    - simpl Support.iverson in &h |- *.
      match (&unit _ &h) with | z0 | o end.
      + leibniz &z0 in |- *.
        match (Nat0.Fast.multiplication.annihilation &a) with | w _ end.
        leibniz &w in |- *.
        ipso (&bottom _).
      + leibniz &o in |- *.
        ipso (Closure.Reflexive.reflexivity _).
    - simpl Support.iverson in &h |- *.
      leibniz (&null _ &h) in |- *.
      ipso (Closure.Reflexive.reflexivity _). }
  lemma sb
    : forall (k : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t2 : Tuple) .
                Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                  (Map.Sorted.Annotated.scale Nat0.Fast.mul
                    (fun (t1 : Tuple) . &f (t1 ++ t2)%list) &m1))
              &m2))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t2 : Tuple) .
                Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&q t2))
              &m2)).
  { intro k.
    leibniz
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t2 : Tuple) .
          Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul (fun (t1 : Tuple) . &f (t1 ++ t2)%list) &m1))
        &k &m2),
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t2 : Tuple) .
          Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&q t2))
        &k &m2)
      in |- *.
    match (&hb &k) with | hle | hz end.
    - ipso (&weighed _ _ _ &hle).
    - leibniz &hz in |- *.
      match (Nat0.Fast.multiplication.annihilation
              ((fun (t2 : Tuple) .
                  Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t1 : Tuple) . &f (t1 ++ t2)%list) &m1))
                &k)) with | _ w1 end.
      leibniz &w1 in |- *.
      ipso (&bottom _). }
  lemma fin
    : Nat0.Fast.LessThanOrEqualTo
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t2 : Tuple) .
              Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t1 : Tuple) . &f (t1 ++ t2)%list) &m1))
            &m2))
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t2 : Tuple) .
              Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&q t2))
            &m2)).
  { ipso
      (@Map.Sorted.Annotated.sum.monotonicity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
        Nat0.Fast.LessThanOrEqualTo _ _ (&bottom Nat0.Fast.Zero) &accumulation &sb). }
  leibniz (weighting.right &f (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2) in |- *.
  ipso &fin.
Qed.

End marginalization. (* Multiplicity.marginalization *)

(* Two values that the comparison [=] finds equal are equal: values of two
 * kinds, and [Null] with anything, never compare as true, and two values
 * of one kind compare as equal only when they are.
 *)
(* Multiplicity.matching *)
Theorem matching
  : forall (v : Value) (w : Value),
      Kleene3.test.true (Comparator.evaluate Comparator.EqualTo v w) = true -> v = w.
Proof.
  intros v w.
  match &v with | x | x | x | end.
  - match &w with | y | y | y | end.
    + intro h.
      simpl Comparator.evaluate in &h.
      match (Value.compare (Value.Number &x) (Value.Number &y)) with | | | end |- ec.
      * simpl in &h.
        ex &h quodlibet.
      * match (Value.comparison.specification (Value.Number &x) (Value.Number &y)) with | _ s end.
        ipso (modus aequans &s, &ec).
      * simpl in &h.
        ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
  - match &w with | y | y | y | end.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h.
      simpl Comparator.evaluate in &h.
      match (Value.compare (Value.Text &x) (Value.Text &y)) with | | | end |- ec.
      * simpl in &h.
        ex &h quodlibet.
      * match (Value.comparison.specification (Value.Text &x) (Value.Text &y)) with | _ s end.
        ipso (modus aequans &s, &ec).
      * simpl in &h.
        ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
  - match &w with | y | y | y | end.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h.
      simpl Comparator.evaluate in &h.
      match (Value.compare (Value.Truth &x) (Value.Truth &y)) with | | | end |- ec.
      * simpl in &h.
        ex &h quodlibet.
      * match (Value.comparison.specification (Value.Truth &x) (Value.Truth &y)) with | _ s end.
        ipso (modus aequans &s, &ec).
      * simpl in &h.
        ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
  - match &w with | y | y | y | end.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
    + intro h. simpl in &h. ex &h quodlibet.
Qed.

(* Two tuples whose values agree on each attribute of [l], [Null] read
 * where a tuple gives none, have one projection onto [l]: [project] reads
 * nothing else.
 *)
(* Multiplicity.agreement *)
Theorem agreement
  : forall (l : List Attribute) (t1 : Tuple) (t2 : Tuple),
      (forall (x : Attribute),
         l contains_member x ->
         (match Tuple.find x t1 with | Some v => v | None => Value.Null end)
         = (match Tuple.find x t2 with | Some v => v | None => Value.Null end)) ->
      Tuple.project l t1 = Tuple.project l t2.
Proof.
  intros l t1 t2.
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
    ipso &g.
Qed.

Module separation. (* Multiplicity.separation *)

(* A concatenation projected onto attributes under no alias of the set [s]
 * that covers its right part is its left part so projected: the right part
 * gives none of those attributes a value.
 *)
(* Multiplicity.separation.left *)
Theorem left
  : forall (l : List Attribute) (s : Menge.Sorted Ascii.String.compare) (t1 : Tuple) (t2 : Tuple),
      (forall (x : Attribute),
         l contains_member x -> Menge.Sorted.test.member (Attribute.alias x) s = false) ->
      Tuple.Covered s t2 ->
      Tuple.project l (t1 ++ t2)%list = Tuple.project l t1.
Proof.
  intros l s t1 t2 hl ht.
  lemma v
    : forall (x : Attribute),
        &l contains_member x ->
        (match Tuple.find x (&t1 ++ &t2)%list with | Some v => v | None => Value.Null end)
        = (match Tuple.find x &t1 with | Some v => v | None => Value.Null end).
  { intros x hx.
    leibniz (Tuple.finding.concatenation &x &t1 &t2) in |- *.
    leibniz (Tuple.finding.absence &s &x &t2 &ht (&hl &x &hx)) in |- *.
    match (Tuple.find &x &t1) with | | v end.
    - ipso (refl _).
    - ipso (refl _). }
  ipso (agreement &l _ _ &v).
Qed.

(* A concatenation projected onto attributes under no alias of the set [s]
 * that covers its left part is its right part so projected: the left part
 * gives none of those attributes a value.
 *)
(* Multiplicity.separation.right *)
Theorem right
  : forall (l : List Attribute) (s : Menge.Sorted Ascii.String.compare) (t1 : Tuple) (t2 : Tuple),
      (forall (x : Attribute),
         l contains_member x -> Menge.Sorted.test.member (Attribute.alias x) s = false) ->
      Tuple.Covered s t1 ->
      Tuple.project l (t1 ++ t2)%list = Tuple.project l t2.
Proof.
  intros l s t1 t2 hl ht.
  lemma v
    : forall (x : Attribute),
        &l contains_member x ->
        (match Tuple.find x (&t1 ++ &t2)%list with | Some v => v | None => Value.Null end)
        = (match Tuple.find x &t2 with | Some v => v | None => Value.Null end).
  { intros x hx.
    leibniz (Tuple.finding.concatenation &x &t1 &t2) in |- *.
    leibniz (Tuple.finding.absence &s &x &t1 &ht (&hl &x &hx)) in |- *.
    ipso (refl _). }
  ipso (agreement &l _ _ &v).
Qed.

End separation. (* Multiplicity.separation *)

Module reading. (* Multiplicity.reading *)

(* The value of an attribute in [t1 ++ t2] is its value in [t1] when the
 * attribute is under no alias of the set that covers [t2].
 *)
(* Multiplicity.reading.left *)
Theorem left
  : forall (x : Attribute) (s : Menge.Sorted Ascii.String.compare) (t1 : Tuple) (t2 : Tuple),
      Menge.Sorted.test.member (Attribute.alias x) s = false -> Tuple.Covered s t2 ->
      Operand.evaluate (Operand.Attribute x) (t1 ++ t2)%list = Operand.evaluate (Operand.Attribute x) t1.
Proof.
  intros x s t1 t2 hx ht.
  simpl Operand.evaluate in |- *.
  leibniz (Tuple.finding.concatenation &x &t1 &t2) in |- *.
  leibniz (Tuple.finding.absence &s &x &t2 &ht &hx) in |- *.
  match (Tuple.find &x &t1) with | | v end.
  - ipso (refl _).
  - ipso (refl _).
Qed.

(* The value of an attribute in [t1 ++ t2] is its value in [t2] when the
 * attribute is under no alias of the set that covers [t1].
 *)
(* Multiplicity.reading.right *)
Theorem right
  : forall (x : Attribute) (s : Menge.Sorted Ascii.String.compare) (t1 : Tuple) (t2 : Tuple),
      Menge.Sorted.test.member (Attribute.alias x) s = false -> Tuple.Covered s t1 ->
      Operand.evaluate (Operand.Attribute x) (t1 ++ t2)%list = Operand.evaluate (Operand.Attribute x) t2.
Proof.
  intros x s t1 t2 hx ht.
  simpl Operand.evaluate in |- *.
  leibniz (Tuple.finding.concatenation &x &t1 &t2) in |- *.
  leibniz (Tuple.finding.absence &s &x &t1 &ht &hx) in |- *.
  ipso (refl _).
Qed.

End reading. (* Multiplicity.reading *)

Module partnering. (* Multiplicity.partnering *)

(* A tuple [t1] of the left side of a join on [a = b] meets at most one
 * partner in [m2] when [b] alone is a key of [m2]: every partner projects
 * onto the key as the tuple of [b] alone with the value of [a] in [t1],
 * and the key counts that tuple at most once. The aliases [s1] and [s2]
 * keep the sides apart, so [a] is read on the left and [b] on the right.
 *)
(* Multiplicity.partnering.left *)
Theorem left
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (a : Attribute) (b : Attribute) (k2 : Menge.Sorted Attribute.compare)
      (m2 : Database.Relation.T Nat0.Fast) (t1 : Tuple),
      Tuple.Covered s1 t1 ->
      (forall (t : Tuple),
         Tuple.Covered s2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2 = Nat0.Fast.Zero) ->
      Menge.Sorted.test.member (Attribute.alias a) s2 = false ->
      Menge.Sorted.test.member (Attribute.alias b) s1 = false ->
      (forall (x : Attribute), Menge.Sorted.convert.into.list k2 contains_member x -> x = b) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k2 m2 ->
      Nat0.Fast.LessThanOrEqualTo
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t2 : Tuple) .
              Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b))
                (t1 ++ t2)%list)
            m2))
        (Nat0.Fast.Positive Nat.Fast.Unity).
Proof.
  intros s1 s2 a b k2 m2 t1 ht1 hc2 ha hb hk2 key2.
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
    : forall (k : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo k Nat0.Fast.Zero -> k = Nat0.Fast.Zero.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso &z.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | j z end.
      match (Nat0.Fast.addition.conicality _ _ &z) with | _ w end.
      ex &w quodlibet. }
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  (* Where the condition holds, the right tuple projects onto the key as the
   * one-attribute tuple of [b] with the value of [a] on the left. *)
  lemma pt
    : forall (t2 : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t3 : Tuple) .
                Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
                  (&t1 ++ t3)%list)
              &m2))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t3 : Tuple) .
                Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k2) t3)
                    (Tuple.project (Menge.Sorted.convert.into.list &k2)
                      (List.Cons
                        (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
                        List.Nil))))
              &m2)).
  { intro t2.
    leibniz
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t3 : Tuple) .
          Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
            (&t1 ++ t3)%list)
        &t2 &m2),
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t3 : Tuple) .
          Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Ordered.equal_to Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k2) t3)
              (Tuple.project (Menge.Sorted.convert.into.list &k2)
                (List.Cons
                  (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
                  List.Nil))))
        &t2 &m2)
      in |- *.
    match (&hc2 &t2) with | ht2 | hz2 end.
    - simpl Predicate.indicator in |- *.
      match
        (Kleene3.test.true
          (Predicate.evaluate
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
            (&t1 ++ &t2)%list))
      with | | end |- hx.
      + let proof mv
          := (matching
               (Operand.evaluate (Operand.Attribute &a) (&t1 ++ &t2)%list)
               (Operand.evaluate (Operand.Attribute &b) (&t1 ++ &t2)%list) &hx).
        leibniz (reading.left &a &s2 &t1 &t2 &ha &ht2), (reading.right &b &s1 &t1 &t2 &hb &ht1)
          in &mv.
        lemma v
          : forall (x : Attribute),
              Menge.Sorted.convert.into.list &k2 contains_member x ->
              (match Tuple.find x &t2 with | Some v => v | None => Value.Null end)
              = (match
                   Tuple.find x
                     (List.Cons
                       (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
                       List.Nil)
                 with
                 | Some v => v
                 | None => Value.Null
                 end).
        { intros x hx'.
          leibniz (&hk2 &x &hx') in |- *.
          leibniz (Tuple.finding.singleton &b (Operand.evaluate (Operand.Attribute &a) &t1)) in |- *.
          ipso (symm &mv). }
        let proof pe := agreement (Menge.Sorted.convert.into.list &k2) _ _ &v.
        leibniz &pe in |- *.
        leibniz
          (modus aequans
            (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
              (Tuple.project (Menge.Sorted.convert.into.list &k2)
                (List.Cons
                  (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
                  List.Nil))
              (Tuple.project (Menge.Sorted.convert.into.list &k2)
                (List.Cons
                  (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
                  List.Nil))),
            (refl _))
          in |- *.
        ipso (Closure.Reflexive.reflexivity _).
      + simpl Support.iverson in |- *.
        match (Nat0.Fast.multiplication.annihilation
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t2 &m2)) with | z _ end.
        leibniz &z in |- *.
        ipso (&bottom _).
    - leibniz &hz2 in |- *.
      match (Nat0.Fast.multiplication.annihilation
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
                (&t1 ++ &t2)%list)) with | _ z end.
      leibniz &z in |- *.
      ipso (&bottom _). }
  let proof mono
    := (@Map.Sorted.Annotated.sum.monotonicity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
         Nat0.Fast.LessThanOrEqualTo _ _ (&bottom Nat0.Fast.Zero) &accumulation &pt).
  let proof sp
    := (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
         Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
         (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2
         (Tuple.project (Menge.Sorted.convert.into.list &k2)
           (List.Cons
             (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
             List.Nil))).
  leibniz (symm &sp) in &mono.
  (* The count of the key in the right side is its own indicator. *)
  simpl Database.Relation.Key in &key2.
  simpl Map.Sorted.Annotated.Coincident in &key2.
  let proof kw
    := (&key2
         (Tuple.project (Menge.Sorted.convert.into.list &k2)
           (List.Cons
             (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
             List.Nil))).
  leibniz
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
      (Tuple.project (Menge.Sorted.convert.into.list &k2)
        (List.Cons
          (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
          List.Nil))
      (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
        (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2)
      &h0)
    in &kw.
  simpl Support.indicator in &kw.
  match
    (Support.test Nat0.Fast.Zero
      (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
        (Tuple.project (Menge.Sorted.convert.into.list &k2)
          (List.Cons
            (Product.introduction &b (Operand.evaluate (Operand.Attribute &a) &t1))
            List.Nil))
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2)))
  with | | end |- ht.
  - simpl Support.iverson in &kw.
    leibniz &kw in &mono.
    ipso &mono.
  - simpl Support.iverson in &kw.
    leibniz &kw in &mono.
    leibniz (&null _ &mono) in |- *.
    ipso (&bottom _).
Qed.

(* A tuple [t2] of the right side of a join on [a = b] meets at most one
 * partner in [m1] when [a] alone is a key of [m1]: every partner projects
 * onto the key as the tuple of [a] alone with the value of [b] in [t2],
 * and the key counts that tuple at most once.
 *)
(* Multiplicity.partnering.right *)
Theorem right
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (a : Attribute) (b : Attribute) (k1 : Menge.Sorted Attribute.compare)
      (m1 : Database.Relation.T Nat0.Fast) (t2 : Tuple),
      Tuple.Covered s2 t2 ->
      (forall (t : Tuple),
         Tuple.Covered s1 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1 = Nat0.Fast.Zero) ->
      Menge.Sorted.test.member (Attribute.alias a) s2 = false ->
      Menge.Sorted.test.member (Attribute.alias b) s1 = false ->
      (forall (x : Attribute), Menge.Sorted.convert.into.list k1 contains_member x -> x = a) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1 m1 ->
      Nat0.Fast.LessThanOrEqualTo
        (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t1 : Tuple) .
              Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b))
                (t1 ++ t2)%list)
            m1))
        (Nat0.Fast.Positive Nat.Fast.Unity).
Proof.
  intros s1 s2 a b k1 m1 t2 ht2 hc1 ha hb hk1 key1.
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
    : forall (k : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo k Nat0.Fast.Zero -> k = Nat0.Fast.Zero.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso &z.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | j z end.
      match (Nat0.Fast.addition.conicality _ _ &z) with | _ w end.
      ex &w quodlibet. }
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  (* Where the condition holds, the left tuple projects onto the key as the
   * one-attribute tuple of [a] with the value of [b] on the right. *)
  lemma pt
    : forall (t1 : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t3 : Tuple) .
                Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
                  (t3 ++ &t2)%list)
              &m1))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t3 : Tuple) .
                Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) t3)
                    (Tuple.project (Menge.Sorted.convert.into.list &k1)
                      (List.Cons
                        (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
                        List.Nil))))
              &m1)).
  { intro t1.
    leibniz
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t3 : Tuple) .
          Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
            (t3 ++ &t2)%list)
        &t1 &m1),
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t3 : Tuple) .
          Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Ordered.equal_to Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k1) t3)
              (Tuple.project (Menge.Sorted.convert.into.list &k1)
                (List.Cons
                  (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
                  List.Nil))))
        &t1 &m1)
      in |- *.
    match (&hc1 &t1) with | ht1 | hz1 end.
    - simpl Predicate.indicator in |- *.
      match
        (Kleene3.test.true
          (Predicate.evaluate
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
            (&t1 ++ &t2)%list))
      with | | end |- hx.
      + let proof mv
          := (matching
               (Operand.evaluate (Operand.Attribute &a) (&t1 ++ &t2)%list)
               (Operand.evaluate (Operand.Attribute &b) (&t1 ++ &t2)%list) &hx).
        leibniz (reading.left &a &s2 &t1 &t2 &ha &ht2), (reading.right &b &s1 &t1 &t2 &hb &ht1)
          in &mv.
        lemma v
          : forall (x : Attribute),
              Menge.Sorted.convert.into.list &k1 contains_member x ->
              (match Tuple.find x &t1 with | Some v => v | None => Value.Null end)
              = (match
                   Tuple.find x
                     (List.Cons
                       (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
                       List.Nil)
                 with
                 | Some v => v
                 | None => Value.Null
                 end).
        { intros x hx'.
          leibniz (&hk1 &x &hx') in |- *.
          leibniz (Tuple.finding.singleton &a (Operand.evaluate (Operand.Attribute &b) &t2)) in |- *.
          ipso &mv. }
        let proof pe := agreement (Menge.Sorted.convert.into.list &k1) _ _ &v.
        leibniz &pe in |- *.
        leibniz
          (modus aequans
            (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
              (Tuple.project (Menge.Sorted.convert.into.list &k1)
                (List.Cons
                  (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
                  List.Nil))
              (Tuple.project (Menge.Sorted.convert.into.list &k1)
                (List.Cons
                  (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
                  List.Nil))),
            (refl _))
          in |- *.
        ipso (Closure.Reflexive.reflexivity _).
      + simpl Support.iverson in |- *.
        match (Nat0.Fast.multiplication.annihilation
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t1 &m1)) with | z _ end.
        leibniz &z in |- *.
        ipso (&bottom _).
    - leibniz &hz1 in |- *.
      match (Nat0.Fast.multiplication.annihilation
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b))
                (&t1 ++ &t2)%list)) with | _ z end.
      leibniz &z in |- *.
      ipso (&bottom _). }
  let proof mono
    := (@Map.Sorted.Annotated.sum.monotonicity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
         Nat0.Fast.LessThanOrEqualTo _ _ (&bottom Nat0.Fast.Zero) &accumulation &pt).
  let proof sp
    := (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
         Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
         (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1
         (Tuple.project (Menge.Sorted.convert.into.list &k1)
           (List.Cons
             (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
             List.Nil))).
  leibniz (symm &sp) in &mono.
  simpl Database.Relation.Key in &key1.
  simpl Map.Sorted.Annotated.Coincident in &key1.
  let proof kw
    := (&key1
         (Tuple.project (Menge.Sorted.convert.into.list &k1)
           (List.Cons
             (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
             List.Nil))).
  leibniz
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
      (Tuple.project (Menge.Sorted.convert.into.list &k1)
        (List.Cons
          (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
          List.Nil))
      (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
        (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1)
      &h0)
    in &kw.
  simpl Support.indicator in &kw.
  match
    (Support.test Nat0.Fast.Zero
      (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
        (Tuple.project (Menge.Sorted.convert.into.list &k1)
          (List.Cons
            (Product.introduction &a (Operand.evaluate (Operand.Attribute &b) &t2))
            List.Nil))
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1)))
  with | | end |- ht.
  - simpl Support.iverson in &kw.
    leibniz &kw in &mono.
    ipso &mono.
  - simpl Support.iverson in &kw.
    leibniz &kw in &mono.
    leibniz (&null _ &mono) in |- *.
    ipso (&bottom _).
Qed.

End partnering. (* Multiplicity.partnering *)

(* Projecting onto [l2] and then onto [l1] is projecting onto [l1] at once
 * when [l2] holds every attribute of [l1]: the first projection keeps the
 * value of each of them.
 *)
(* Multiplicity.restriction *)
Theorem restriction
  : forall (l1 : List Attribute) (l2 : List Attribute) (t : Tuple),
      (forall (x : Attribute), l1 contains_member x -> l2 contains_member x) ->
      Tuple.project l1 (Tuple.project l2 t) = Tuple.project l1 t.
Proof.
  intros l1 l2 t hl.
  lemma v
    : forall (x : Attribute),
        &l1 contains_member x ->
        (match Tuple.find x (Tuple.project &l2 &t) with | Some v => v | None => Value.Null end)
        = (match Tuple.find x &t with | Some v => v | None => Value.Null end).
  { intros x hx.
    leibniz (Tuple.finding.projection &l2 &x &t (&hl &x &hx)) in |- *.
    ipso (refl _). }
  ipso (agreement &l1 _ _ &v).
Qed.

(* Where the projection of [t1 ++ t2] onto the union of two keys is [u],
 * the projections of [t1] and [t2] onto the two keys are those of [u], as
 * long as [k1] names no attribute under an alias of [s2], which covers
 * [t2], and [k2] none under an alias of [s1], which covers [t1].
 *)
(* Multiplicity.splitting *)
Theorem splitting
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (k1 : Menge.Sorted Attribute.compare) (k2 : Menge.Sorted Attribute.compare)
      (t1 : Tuple) (t2 : Tuple) (u : Tuple),
      Tuple.Covered s1 t1 -> Tuple.Covered s2 t2 ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k1 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s2 = false) ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k2 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s1 = false) ->
      Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union k1 k2)) (t1 ++ t2)%list = u ->
      Tuple.project (Menge.Sorted.convert.into.list k1) t1
      = Tuple.project (Menge.Sorted.convert.into.list k1) u
      /\ Tuple.project (Menge.Sorted.convert.into.list k2) t2
         = Tuple.project (Menge.Sorted.convert.into.list k2) u.
Proof.
  intros s1 s2 k1 k2 t1 t2 u ht1 ht2 hk1 hk2 e.
  lemma sub1
    : forall (x : Attribute),
        Menge.Sorted.convert.into.list &k1 contains_member x ->
        Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2) contains_member x.
  { intros x hx.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
    modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &hm, _) |- hu.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hu |- g.
    ipso &g. }
  lemma sub2
    : forall (x : Attribute),
        Menge.Sorted.convert.into.list &k2 contains_member x ->
        Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2) contains_member x.
  { intros x hx.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
    modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin _, &hm) |- hu.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hu |- g.
    ipso &g. }
  leibniz (symm &e) in |- *.
  leibniz (restriction _ _ (&t1 ++ &t2)%list &sub1), (restriction _ _ (&t1 ++ &t2)%list &sub2) in |- *.
  leibniz (separation.left _ &s2 &t1 &t2 &hk1 &ht2), (separation.right _ &s1 &t1 &t2 &hk2 &ht1) in |- *.
  ipso (conjoin (refl _), (refl _)).
Qed.

(* The count at [u] of a left join pushed along [p] is the sum of two
 * parts, each weighted by whether [p] sends a tuple to [u]: the tuples of
 * the join that meet [a = b], and the tuples of [m1] that meet no partner
 * in [m2].
 *)
(* Multiplicity.opening *)
Theorem opening
  : forall (p : Tuple -> Tuple) (u : Tuple) (a : Attribute) (b : Attribute)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare p
          (Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            (Nat0.Fast.Positive Nat.Fast.Unity) a b m1 m2))
      = Nat0.Fast.add
          (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t : Tuple) .
                Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare (p t) u))
                  (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute a) (Operand.Attribute b)) t))
              (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2)))
          (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t1 : Tuple) .
                Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare (p t1) u))
                  (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                      (Map.Sorted.Annotated.scale Nat0.Fast.mul
                        (fun (t2 : Tuple) .
                          Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                            (Predicate.Comparison Comparator.EqualTo
                              (Operand.Attribute a) (Operand.Attribute b))
                            (t1 ++ t2)%list)
                        m2))))
              m1)).
Proof.
  intros p u a b m1 m2.
  leibniz
    (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
      Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
      &p
      (Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
        (Nat0.Fast.Positive Nat.Fast.Unity) &a &b &m1 &m2)
      &u)
    in |- *.
  (* The weight of [u] is spread over the two parts, and joins the weight
   * that each part already has. *)
  lemma spread
    : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (fun (t : Tuple) .
            Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare (&p t) &u))
          (Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            (Nat0.Fast.Positive Nat.Fast.Unity) &a &b &m1 &m2))
        (Map.Sorted.Annotated.add Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t : Tuple) .
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare (&p t) &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)) t))
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t1 : Tuple) .
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare (&p t1) &u))
                (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) .
                        Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (t1 ++ t2)%list)
                      &m2))))
            &m1)).
  { simpl Map.Sorted.Annotated.Coincident in |- *.
    intro k.
    lemma unfolded
      : Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
          (Nat0.Fast.Positive Nat.Fast.Unity) &a &b &m1 &m2
        = Map.Sorted.Annotated.add Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo
                  (Operand.Attribute &a) (Operand.Attribute &b)))
              (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t1 : Tuple) .
                Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) .
                        Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (t1 ++ t2)%list)
                      &m2)))
              &m1).
    { ipso (refl _). }
    leibniz &unfolded in |- *.
    lemma alg
      : forall (i : Nat0.Fast) (x : Nat0.Fast) (c : Nat0.Fast) (y : Nat0.Fast) (n : Nat0.Fast),
          Nat0.Fast.mul i (Nat0.Fast.add (Nat0.Fast.mul x c) (Nat0.Fast.mul y n))
          = Nat0.Fast.add (Nat0.Fast.mul (Nat0.Fast.mul i x) c) (Nat0.Fast.mul (Nat0.Fast.mul i y) n).
    { intros i x c y n.
      match (Nat0.Fast.multiplication.distributivity.over.addition &i
              (Nat0.Fast.mul &x &c) (Nat0.Fast.mul &y &n)) with | d _ end.
      leibniz &d in |- *.
      leibniz (Nat0.Fast.multiplication.associativity &i &x &c),
              (Nat0.Fast.multiplication.associativity &i &y &n) in |- *.
      ipso (refl _). }
    let cv := (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                 Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2) in |- *.
    let ch := (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                 (Predicate.Comparison Comparator.EqualTo
                   (Operand.Attribute &a) (Operand.Attribute &b))) in |- *.
    let cm := (fun (t1 : Tuple) .
                 Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                   (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                     (Map.Sorted.Annotated.scale Nat0.Fast.mul
                       (fun (t2 : Tuple) . &ch (t1 ++ t2)%list) &m2))) in |- *.
    let wt := (fun (t : Tuple) .
                 Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                   (Ordered.equal_to Tuple.compare (&p t) &u)) in |- *.
    leibniz
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        &wt &k
        (Map.Sorted.Annotated.add Nat0.Fast.add Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul &ch &cv)
          (Map.Sorted.Annotated.scale Nat0.Fast.mul &cm &m1)))
      in |- *.
    leibniz
      (@Map.Sorted.Annotated.addition.specification _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
        (Map.Sorted.Annotated.scale Nat0.Fast.mul &ch &cv)
        (Map.Sorted.Annotated.scale Nat0.Fast.mul &cm &m1) &k)
      in |- *.
    leibniz
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        &ch &k &cv),
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        &cm &k &m1)
      in |- *.
    leibniz
      (@Map.Sorted.Annotated.addition.specification _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (fun (t : Tuple) .
            Nat0.Fast.mul
              (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare (&p t) &u))
              (&ch t))
          &cv)
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (fun (t1 : Tuple) .
            Nat0.Fast.mul
              (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare (&p t1) &u))
              (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                  (Map.Sorted.Annotated.scale Nat0.Fast.mul
                    (fun (t2 : Tuple) . &ch (t1 ++ t2)%list) &m2))))
          &m1)
        &k)
      in |- *.
    leibniz
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t : Tuple) .
          Nat0.Fast.mul
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare (&p t) &u))
            (&ch t))
        &k &cv),
      (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (fun (t1 : Tuple) .
          Nat0.Fast.mul
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare (&p t1) &u))
            (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) . &ch (t1 ++ t2)%list) &m2))))
        &k &m1)
      in |- *.
    ipso (&alg _ _ _ _ _). }
  leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &spread)
    in |- *.
  ipso (@Map.Sorted.Annotated.sum.additivity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _).
Qed.

Module joining. (* Multiplicity.joining *)

(* A join on [a = b] keeps a key [k1] of its left side when [b] alone is a
 * key [k2] of its right side: each tuple of the left side meets at most one
 * partner, so the join counts each projection onto [k1] at most as often
 * as the left side does. The aliases [s1] and [s2] keep the sides apart,
 * and [k1] names no attribute of the right side.
 *)
(* Multiplicity.joining.left *)
Theorem left
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (a : Attribute) (b : Attribute) (k1 : Menge.Sorted Attribute.compare)
      (k2 : Menge.Sorted Attribute.compare)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         Tuple.Covered s1 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1 = Nat0.Fast.Zero) ->
      (forall (t : Tuple),
         Tuple.Covered s2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2 = Nat0.Fast.Zero) ->
      Menge.Sorted.test.member (Attribute.alias a) s2 = false ->
      Menge.Sorted.test.member (Attribute.alias b) s1 = false ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k1 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s2 = false) ->
      (forall (x : Attribute), Menge.Sorted.convert.into.list k2 contains_member x -> x = b) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1 m1 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k2 m2 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b)))
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul Tuple.compare
            (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2)).
Proof.
  intros s1 s2 a b k1 k2 m1 m2 hc1 hc2 ha hb hk1 hk2 key1 key2.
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
      let proof s3
        := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &w &k &n).
      leibniz &s3 in |- *.
      ipso (&hw &k). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &c)
      in |- *.
    ipso (Map.Sorted.Annotated.sum.emptiness Tuple.compare Nat0.Fast.add Nat0.Fast.Zero). }
  lemma hle
    : forall (u : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k1))
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)))
                (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                  Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1)).
  { intro u.
    leibniz
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list &k1))
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b)))
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        &u),
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1 &u)
      in |- *.
    (* The two weights on the join become one. *)
    lemma merged
      : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t : Tuple) .
              Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list &k1) t) &u))
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo
                  (Operand.Attribute &a) (Operand.Attribute &b)))
              (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)))
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t : Tuple) .
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) t) &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)) t))
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)).
    { simpl Map.Sorted.Annotated.Coincident in |- *.
      intro k.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (t : Tuple) .
            Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t) &u))
          &k
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Predicate.Comparison Comparator.EqualTo
                (Operand.Attribute &a) (Operand.Attribute &b)))
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)))
        in |- *.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo
              (Operand.Attribute &a) (Operand.Attribute &b)))
          &k
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        in |- *.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (t : Tuple) .
            Nat0.Fast.mul
              (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list &k1) t) &u))
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo
                  (Operand.Attribute &a) (Operand.Attribute &b)) t))
          &k
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        in |- *.
      ipso (symm (Nat0.Fast.multiplication.associativity _ _ _)). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _
               &merged) in |- *.
    (* Each left tuple: its partners, kept only where it projects onto [u]. *)
    lemma core
      : forall (t1 : Tuple),
          Tuple.Covered &s1 t1 ->
          Nat0.Fast.LessThanOrEqualTo
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t2 : Tuple) .
                  Nat0.Fast.mul
                    (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Ordered.equal_to Tuple.compare
                        (Tuple.project (Menge.Sorted.convert.into.list &k1) (t1 ++ t2)%list) &u))
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (t1 ++ t2)%list))
                &m2))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u)).
    { intros t1 ht1.
      match
        (Ordered.equal_to Tuple.compare (Tuple.project (Menge.Sorted.convert.into.list &k1) &t1) &u)
      with | | end |- hq.
      - lemma ex
          : forall (t2 : Tuple),
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) (&t1 ++ t2)%list) &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (&t1 ++ t2)%list)
              = Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (&t1 ++ t2)%list
              \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 &m2 = Nat0.Fast.Zero.
        { intro t2.
          match (&hc2 &t2) with | ht2 | hz2 end.
          - leibniz (separation.left (Menge.Sorted.convert.into.list &k1) &s2 &t1 &t2 &hk1 &ht2)
              in |- *.
            leibniz &hq in |- *.
            match (Nat0.Fast.multiplication.identity
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ &t2)%list)) with | l _ end.
            ipso (disjoin &l, _).
          - ipso (disjoin _, &hz2). }
        let proof c
          := (@Map.Sorted.Annotated.scaling.extensionality _ _ _ _ _
               Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
               _ _ &m2 &ex).
        leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _
                   &c) in |- *.
        ipso (partnering.left &s1 &s2 &a &b &k2 &m2 &t1 &ht1 &hc2 &ha &hb &hk2 &key2).
      - lemma zz
          : forall (t2 : Tuple),
              Nat0.Fast.mul
                (Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare
                      (Tuple.project (Menge.Sorted.convert.into.list &k1) (&t1 ++ t2)%list) &u))
                  (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ t2)%list))
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 &m2)
              = Nat0.Fast.Zero.
        { intro t2.
          match (&hc2 &t2) with | ht2 | hz2 end.
          - leibniz (separation.left (Menge.Sorted.convert.into.list &k1) &s2 &t1 &t2 &hk1 &ht2)
              in |- *.
            leibniz &hq in |- *.
            simpl Support.iverson in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ &t2)%list)) with | z1 _ end.
            leibniz &z1 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t2 &m2)) with | z2 _ end.
            ipso &z2.
          - leibniz &hz2 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project (Menge.Sorted.convert.into.list &k1) (&t1 ++ &t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ &t2)%list))) with | _ z end.
            ipso &z. }
        leibniz (&vanished _ &m2 &zz) in |- *.
        ipso (Closure.Reflexive.reflexivity _). }
    lemma padded
      : forall (x : Nat0.Fast) (y : Nat0.Fast),
          Nat0.Fast.LessThanOrEqualTo x y ->
          Nat0.Fast.LessThanOrEqualTo (Nat0.Fast.add x Nat0.Fast.Zero) y.
    { intros x y h.
      match (Nat0.Fast.addition.identity &x) with | _ r end.
      leibniz &r in |- *.
      ipso &h. }
    lemma unpadded
      : forall (x : Nat0.Fast) (y : Nat0.Fast),
          Nat0.Fast.LessThanOrEqualTo (Nat0.Fast.add x Nat0.Fast.Zero) y ->
          Nat0.Fast.LessThanOrEqualTo x y.
    { intros x y h.
      match (Nat0.Fast.addition.identity &x) with | _ r end.
      leibniz &r in &h.
      ipso &h. }
    lemma hper
      : forall (t1 : Tuple),
          Nat0.Fast.LessThanOrEqualTo
            (Nat0.Fast.add
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project (Menge.Sorted.convert.into.list &k1) (t1 ++ t2)%list) &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (t1 ++ t2)%list))
                  &m2))
              Nat0.Fast.Zero)
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u))
          \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1 &m1 = Nat0.Fast.Zero.
    { intro t1.
      match (&hc1 &t1) with | ht1 | hz1 end.
      - ipso (disjoin (&padded _ _ (&core &t1 &ht1)), _).
      - ipso (disjoin _, &hz1). }
    let proof mg
      := (marginalization.left
           (fun (t : Tuple) .
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) t) &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)) t))
           (fun (_ : Tuple) . Nat0.Fast.Zero)
           (fun (t1 : Tuple) .
              Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u)
           &m1 &m2 &hper).
    lemma z0
      : forall (k : Tuple),
          Nat0.Fast.mul ((fun (_ : Tuple) . Nat0.Fast.Zero) k)
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k &m1) = Nat0.Fast.Zero.
    { intro k.
      match (Nat0.Fast.multiplication.annihilation
              (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &k &m1)) with | z _ end.
      ipso &z. }
    leibniz (&vanished _ &m1 &z0) in &mg.
    ipso (&unpadded _ _ &mg).
  }
  ipso
    (bounding &k1 _ &k1 &m1 (fun (u : Tuple) . u) &key1 &hle).
Qed.

(* A join on [a = b] keeps a key [k2] of its right side when [a] alone is a
 * key [k1] of its left side: each tuple of the right side meets at most one
 * partner, so the join counts each projection onto [k2] at most as often
 * as the right side does. The aliases [s1] and [s2] keep the sides apart,
 * and [k2] names no attribute of the left side.
 *)
(* Multiplicity.joining.right *)
Theorem right
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (a : Attribute) (b : Attribute) (k1 : Menge.Sorted Attribute.compare)
      (k2 : Menge.Sorted Attribute.compare)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         Tuple.Covered s1 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1 = Nat0.Fast.Zero) ->
      (forall (t : Tuple),
         Tuple.Covered s2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2 = Nat0.Fast.Zero) ->
      Menge.Sorted.test.member (Attribute.alias a) s2 = false ->
      Menge.Sorted.test.member (Attribute.alias b) s1 = false ->
      (forall (x : Attribute), Menge.Sorted.convert.into.list k1 contains_member x -> x = a) ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k2 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s1 = false) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1 m1 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k2 m2 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k2
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b)))
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul Tuple.compare
            (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2)).
Proof.
  intros s1 s2 a b k1 k2 m1 m2 hc1 hc2 ha hb hk1 hk2 key1 key2.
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
      let proof s3
        := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &w &k &n).
      leibniz &s3 in |- *.
      ipso (&hw &k). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &c)
      in |- *.
    ipso (Map.Sorted.Annotated.sum.emptiness Tuple.compare Nat0.Fast.add Nat0.Fast.Zero). }
  lemma hle
    : forall (u : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k2))
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)))
                (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                  Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2)).
  { intro u.
    leibniz
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list &k2))
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b)))
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        &u),
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2 &u)
      in |- *.
    lemma merged
      : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t : Tuple) .
              Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list &k2) t) &u))
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo
                  (Operand.Attribute &a) (Operand.Attribute &b)))
              (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)))
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t : Tuple) .
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k2) t) &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)) t))
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)).
    { simpl Map.Sorted.Annotated.Coincident in |- *.
      intro k.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (t : Tuple) .
            Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k2) t) &u))
          &k
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Predicate.Comparison Comparator.EqualTo
                (Operand.Attribute &a) (Operand.Attribute &b)))
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)))
        in |- *.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo
              (Operand.Attribute &a) (Operand.Attribute &b)))
          &k
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        in |- *.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (t : Tuple) .
            Nat0.Fast.mul
              (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list &k2) t) &u))
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo
                  (Operand.Attribute &a) (Operand.Attribute &b)) t))
          &k
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        in |- *.
      ipso (symm (Nat0.Fast.multiplication.associativity _ _ _)). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _
               &merged) in |- *.
    lemma core
      : forall (t2 : Tuple),
          Tuple.Covered &s2 t2 ->
          Nat0.Fast.LessThanOrEqualTo
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t1 : Tuple) .
                  Nat0.Fast.mul
                    (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Ordered.equal_to Tuple.compare
                        (Tuple.project (Menge.Sorted.convert.into.list &k2) (t1 ++ t2)%list) &u))
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (t1 ++ t2)%list))
                &m1))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k2) t2) &u)).
    { intros t2 ht2.
      match
        (Ordered.equal_to Tuple.compare (Tuple.project (Menge.Sorted.convert.into.list &k2) &t2) &u)
      with | | end |- hq.
      - lemma ex
          : forall (t1 : Tuple),
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k2) (t1 ++ &t2)%list) &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (t1 ++ &t2)%list)
              = Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (t1 ++ &t2)%list
              \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1 &m1 = Nat0.Fast.Zero.
        { intro t1.
          match (&hc1 &t1) with | ht1 | hz1 end.
          - leibniz (separation.right (Menge.Sorted.convert.into.list &k2) &s1 &t1 &t2 &hk2 &ht1)
              in |- *.
            leibniz &hq in |- *.
            match (Nat0.Fast.multiplication.identity
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ &t2)%list)) with | l _ end.
            ipso (disjoin &l, _).
          - ipso (disjoin _, &hz1). }
        let proof c
          := (@Map.Sorted.Annotated.scaling.extensionality _ _ _ _ _
               Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
               _ _ &m1 &ex).
        leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _
                   &c) in |- *.
        ipso (partnering.right &s1 &s2 &a &b &k1 &m1 &t2 &ht2 &hc1 &ha &hb &hk1 &key1).
      - lemma zz
          : forall (t1 : Tuple),
              Nat0.Fast.mul
                (Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare
                      (Tuple.project (Menge.Sorted.convert.into.list &k2) (t1 ++ &t2)%list) &u))
                  (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (t1 ++ &t2)%list))
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1 &m1)
              = Nat0.Fast.Zero.
        { intro t1.
          match (&hc1 &t1) with | ht1 | hz1 end.
          - leibniz (separation.right (Menge.Sorted.convert.into.list &k2) &s1 &t1 &t2 &hk2 &ht1)
              in |- *.
            leibniz &hq in |- *.
            simpl Support.iverson in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ &t2)%list)) with | z1 _ end.
            leibniz &z1 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t1 &m1)) with | z2 _ end.
            ipso &z2.
          - leibniz &hz1 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project (Menge.Sorted.convert.into.list &k2) (&t1 ++ &t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ &t2)%list))) with | _ z end.
            ipso &z. }
        leibniz (&vanished _ &m1 &zz) in |- *.
        ipso (Closure.Reflexive.reflexivity _). }
    lemma hper
      : forall (t2 : Tuple),
          Nat0.Fast.LessThanOrEqualTo
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t1 : Tuple) .
                  Nat0.Fast.mul
                    (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Ordered.equal_to Tuple.compare
                        (Tuple.project (Menge.Sorted.convert.into.list &k2) (t1 ++ t2)%list) &u))
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (t1 ++ t2)%list))
                &m1))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k2) t2) &u))
          \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 &m2 = Nat0.Fast.Zero.
    { intro t2.
      match (&hc2 &t2) with | ht2 | hz2 end.
      - ipso (disjoin (&core &t2 &ht2), _).
      - ipso (disjoin _, &hz2). }
    ipso
      (marginalization.right
        (fun (t : Tuple) .
           Nat0.Fast.mul
             (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Ordered.equal_to Tuple.compare
                 (Tuple.project (Menge.Sorted.convert.into.list &k2) t) &u))
             (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Predicate.Comparison Comparator.EqualTo
                 (Operand.Attribute &a) (Operand.Attribute &b)) t))
        (fun (t2 : Tuple) .
           Ordered.equal_to Tuple.compare
             (Tuple.project (Menge.Sorted.convert.into.list &k2) t2) &u)
        &m1 &m2 &hper).
  }
  ipso
    (bounding &k2 _ &k2 &m2 (fun (u : Tuple) . u) &key2 &hle).
Qed.

(* A join on [a = b] has the union of a key [k1] of its left side and a key
 * [k2] of its right side as a key: a tuple of the join projects onto [k1]
 * as its left part does and onto [k2] as its right part does, so a
 * projection onto the union is counted at most once by each side. [k1]
 * names no attribute of the right side, and [k2] none of the left.
 *)
(* Multiplicity.joining.union *)
Theorem union
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (a : Attribute) (b : Attribute) (k1 : Menge.Sorted Attribute.compare)
      (k2 : Menge.Sorted Attribute.compare)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         Tuple.Covered s1 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1 = Nat0.Fast.Zero) ->
      (forall (t : Tuple),
         Tuple.Covered s2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2 = Nat0.Fast.Zero) ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k1 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s2 = false) ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k2 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s1 = false) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1 m1 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k2 m2 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Menge.Sorted.union k1 k2)
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b)))
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul Tuple.compare
            (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2)).
Proof.
  intros s1 s2 a b k1 k2 m1 m2 hc1 hc2 hk1 hk2 key1 key2.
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
    : forall (k : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo k Nat0.Fast.Zero -> k = Nat0.Fast.Zero.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso &z.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | j z end.
      match (Nat0.Fast.addition.conicality _ _ &z) with | _ w end.
      ex &w quodlibet. }
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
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
      let proof s3
        := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &w &k &n).
      leibniz &s3 in |- *.
      ipso (&hw &k). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &c)
      in |- *.
    ipso (Map.Sorted.Annotated.sum.emptiness Tuple.compare Nat0.Fast.add Nat0.Fast.Zero). }
  lemma hle
    : forall (u : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)))
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)))
                (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                  Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
            (Tuple.project (Menge.Sorted.convert.into.list &k1) u)
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1)).
  { intro u.
    leibniz
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)))
        (Map.Sorted.Annotated.scale Nat0.Fast.mul
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo (Operand.Attribute &a) (Operand.Attribute &b)))
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        &u),
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1
        (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))
      in |- *.
    lemma merged
      : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t : Tuple) .
              Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t) &u))
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo
                  (Operand.Attribute &a) (Operand.Attribute &b)))
              (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)))
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (fun (t : Tuple) .
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t)
                    &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)) t))
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)).
    { simpl Map.Sorted.Annotated.Coincident in |- *.
      intro k.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (t : Tuple) .
            Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t) &u))
          &k
          (Map.Sorted.Annotated.scale Nat0.Fast.mul
            (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Predicate.Comparison Comparator.EqualTo
                (Operand.Attribute &a) (Operand.Attribute &b)))
            (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
              Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2)))
        in |- *.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Predicate.Comparison Comparator.EqualTo
              (Operand.Attribute &a) (Operand.Attribute &b)))
          &k
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        in |- *.
      leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (t : Tuple) .
            Nat0.Fast.mul
              (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Ordered.equal_to Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t)
                  &u))
              (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                (Predicate.Comparison Comparator.EqualTo
                  (Operand.Attribute &a) (Operand.Attribute &b)) t))
          &k
          (Map.Sorted.Annotated.convolve Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
            Tuple.compare (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) &m1 &m2))
        in |- *.
      ipso (symm (Nat0.Fast.multiplication.associativity _ _ _)). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _
               &merged) in |- *.
    (* A left tuple counts only where it projects onto the part of [u] on
     * [k1], and then its partners count at most the right side does at the
     * part of [u] on [k2]. *)
    lemma core
      : forall (t1 : Tuple),
          Tuple.Covered &s1 t1 ->
          Nat0.Fast.LessThanOrEqualTo
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t2 : Tuple) .
                  Nat0.Fast.mul
                    (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Ordered.equal_to Tuple.compare
                        (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                          (t1 ++ t2)%list)
                        &u))
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (t1 ++ t2)%list))
                &m2))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1)
                (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))).
    { intros t1 ht1.
      match
        (Ordered.equal_to Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &k1) &t1)
          (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))
      with | | end |- hq.
      - lemma pt
          : forall (t2 : Tuple),
              Nat0.Fast.LessThanOrEqualTo
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
                  (Map.Sorted.Annotated.scale Nat0.Fast.mul
                    (fun (t3 : Tuple) .
                      Nat0.Fast.mul
                        (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Ordered.equal_to Tuple.compare
                            (Tuple.project
                              (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                              (&t1 ++ t3)%list)
                            &u))
                        (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (&t1 ++ t3)%list))
                    &m2))
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
                  (Map.Sorted.Annotated.scale Nat0.Fast.mul
                    (fun (t3 : Tuple) .
                      Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project (Menge.Sorted.convert.into.list &k2) t3)
                          (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)))
                    &m2)).
        { intro t2.
          leibniz
            (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
              Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
              (fun (t3 : Tuple) .
                Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare
                      (Tuple.project
                        (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                        (&t1 ++ t3)%list)
                      &u))
                  (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ t3)%list))
              &t2 &m2),
            (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
              Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
              (fun (t3 : Tuple) .
                Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k2) t3)
                    (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)))
              &t2 &m2)
            in |- *.
          match (&hc2 &t2) with | ht2 | hz2 end.
          - match
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                  (&t1 ++ &t2)%list)
                &u)
            with | | end |- he.
            + let proof e
                := (modus aequans
                     (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                       (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                         (&t1 ++ &t2)%list)
                       &u),
                     &he).
              match (splitting &s1 &s2 &k1 &k2 &t1 &t2 &u &ht1 &ht2 &hk1 &hk2 &e) with | _ e2 end.
              leibniz &e2 in |- *.
              leibniz
                (modus aequans
                  (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                    (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)
                    (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)),
                  (refl _))
                in |- *.
              simpl Predicate.indicator in |- *.
              match
                (Kleene3.test.true
                  (Predicate.evaluate
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ &t2)%list))
              with | | end |- hx.
              * ipso (Closure.Reflexive.reflexivity _).
              * ipso (&bottom _).
            + ipso (&bottom _).
          - leibniz &hz2 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (&t1 ++ &t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ &t2)%list))) with | _ z end.
            leibniz &z in |- *.
            ipso (&bottom _). }
        let proof mono
          := (@Map.Sorted.Annotated.sum.monotonicity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
               Nat0.Fast.LessThanOrEqualTo _ _ (&bottom Nat0.Fast.Zero) &accumulation &pt).
        let proof sp
          := (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
               Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
               (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2
               (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)).
        leibniz (symm &sp) in &mono.
        let proof key2' := &key2.
        simpl Database.Relation.Key in &key2'.
        simpl Map.Sorted.Annotated.Coincident in &key2'.
        let proof kw := (&key2' (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)).
        leibniz
          (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
            (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2)
            &h0)
          in &kw.
        simpl Support.indicator in &kw.
        match
          (Support.test Nat0.Fast.Zero
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
              (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)
              (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2)))
        with | | end |- ht.
        + simpl Support.iverson in &kw.
          leibniz &kw in &mono.
          ipso &mono.
        + simpl Support.iverson in &kw.
          leibniz &kw in &mono.
          leibniz (&null _ &mono) in |- *.
          ipso (&bottom _).
      - lemma zz
          : forall (t2 : Tuple),
              Nat0.Fast.mul
                (Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare
                      (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                        (&t1 ++ t2)%list)
                      &u))
                  (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ t2)%list))
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 &m2)
              = Nat0.Fast.Zero.
        { intro t2.
          match (&hc2 &t2) with | ht2 | hz2 end.
          - match
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                  (&t1 ++ &t2)%list)
                &u)
            with | | end |- he.
            + let proof e
                := (modus aequans
                     (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                       (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                         (&t1 ++ &t2)%list)
                       &u),
                     &he).
              match (splitting &s1 &s2 &k1 &k2 &t1 &t2 &u &ht1 &ht2 &hk1 &hk2 &e) with | e1 _ end.
              leibniz &e1 in &hq.
              leibniz
                (modus aequans
                  (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) &u)
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) &u)),
                  (refl _))
                in &hq.
              ex &hq quodlibet.
            + ipso (refl _).
          - leibniz &hz2 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (&t1 ++ &t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ &t2)%list))) with | _ z end.
            ipso &z. }
        leibniz (&vanished _ &m2 &zz) in |- *.
        ipso (Closure.Reflexive.reflexivity _). }
    lemma unpadded
      : forall (x : Nat0.Fast) (y : Nat0.Fast),
          Nat0.Fast.LessThanOrEqualTo (Nat0.Fast.add x Nat0.Fast.Zero) y ->
          Nat0.Fast.LessThanOrEqualTo x y.
    { intros x y h.
      match (Nat0.Fast.addition.identity &x) with | _ r end.
      leibniz &r in &h.
      ipso &h. }
    lemma hper
      : forall (t1 : Tuple),
          Nat0.Fast.LessThanOrEqualTo
            (Nat0.Fast.add
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (t1 ++ t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (t1 ++ t2)%list))
                  &m2))
              Nat0.Fast.Zero)
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1)
                (Tuple.project (Menge.Sorted.convert.into.list &k1) &u)))
          \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1 &m1 = Nat0.Fast.Zero.
    { intro t1.
      match (&hc1 &t1) with | ht1 | hz1 end.
      - let proof c := &core &t1 &ht1.
        match (Nat0.Fast.addition.identity
                (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                  (Map.Sorted.Annotated.scale Nat0.Fast.mul
                    (fun (t2 : Tuple) .
                      Nat0.Fast.mul
                        (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Ordered.equal_to Tuple.compare
                            (Tuple.project
                              (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                              (&t1 ++ t2)%list)
                            &u))
                        (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (&t1 ++ t2)%list))
                    &m2))) with | _ r end.
        leibniz (symm &r) in &c.
        ipso (disjoin &c, _).
      - ipso (disjoin _, &hz1). }
    let proof mg
      := (marginalization.left
           (fun (t : Tuple) .
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t)
                    &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b)) t))
           (fun (_ : Tuple) . Nat0.Fast.Zero)
           (fun (t1 : Tuple) .
              Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1)
                (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))
           &m1 &m2 &hper).
    lemma z0
      : forall (k : Tuple),
          Nat0.Fast.mul ((fun (_ : Tuple) . Nat0.Fast.Zero) k)
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero k &m1) = Nat0.Fast.Zero.
    { intro k.
      match (Nat0.Fast.multiplication.annihilation
              (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &k &m1)) with | z _ end.
      ipso &z. }
    leibniz (&vanished _ &m1 &z0) in &mg.
    ipso (&unpadded _ _ &mg).
  }
  ipso
    (bounding (Menge.Sorted.union &k1 &k2) _ &k1 &m1
      (fun (u : Tuple) . Tuple.project (Menge.Sorted.convert.into.list &k1) u) &key1 &hle).
Qed.

End joining. (* Multiplicity.joining *)

Module left_joining. (* Multiplicity.left_joining *)

(* A left join on [a = b] keeps a key [k1] of its left side when [b] alone
 * is a key [k2] of its right side: a tuple of the left side meets at most
 * one partner, and is kept without a partner only when it meets none, so
 * the two together count it at most once. The aliases [s1] and [s2] keep
 * the sides apart, and [k1] names no attribute of the right side.
 *)
(* Multiplicity.left_joining.left *)
Theorem left
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (a : Attribute) (b : Attribute) (k1 : Menge.Sorted Attribute.compare)
      (k2 : Menge.Sorted Attribute.compare)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         Tuple.Covered s1 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1 = Nat0.Fast.Zero) ->
      (forall (t : Tuple),
         Tuple.Covered s2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2 = Nat0.Fast.Zero) ->
      Menge.Sorted.test.member (Attribute.alias a) s2 = false ->
      Menge.Sorted.test.member (Attribute.alias b) s1 = false ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k1 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s2 = false) ->
      (forall (x : Attribute), Menge.Sorted.convert.into.list k2 contains_member x -> x = b) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1 m1 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k2 m2 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1
        (Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
          (Nat0.Fast.Positive Nat.Fast.Unity) a b m1 m2).
Proof.
  intros s1 s2 a b k1 k2 m1 m2 hc1 hc2 ha hb hk1 hk2 key1 key2.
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
      let proof s3
        := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &w &k &n).
      leibniz &s3 in |- *.
      ipso (&hw &k). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &c)
      in |- *.
    ipso (Map.Sorted.Annotated.sum.emptiness Tuple.compare Nat0.Fast.add Nat0.Fast.Zero). }
  lemma unit
    : forall (k : Nat0.Fast),
        Nat0.Fast.LessThanOrEqualTo k (Nat0.Fast.Positive Nat.Fast.Unity) ->
        k = Nat0.Fast.Zero \/ k = Nat0.Fast.Positive Nat.Fast.Unity.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso (disjoin _, &z).
    - match &k with | | p end.
      + ipso (disjoin (refl Nat0.Fast.Zero), _).
      + simpl Nat0.Fast.LessThan in &l.
        match &l with | j z end.
        mutatis mutandis in &z.
        match (Nat.Fast.convert.into.nat &p) with | | q end.
        * simpl in &z.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &z |- z'.
          simpl in &z'.
          ex &z' quodlibet.
        * simpl in &z.
          congru (fun (x : Nat0) . match x with | Nat0.Zero => Nat.One | Nat0.Positive y => y end),
            &z |- z'.
          simpl in &z'.
          ex &z' quodlibet. }
  lemma hle
    : forall (u : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k1))
              (Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                (Nat0.Fast.Positive Nat.Fast.Unity) &a &b &m1 &m2)))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1)).
  { intro u.
    leibniz (opening (Tuple.project (Menge.Sorted.convert.into.list &k1)) &u &a &b &m1 &m2) in |- *.
    leibniz
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1 &u)
      in |- *.
    (* Each left tuple: its partners and itself without a partner count
     * together at most one, and only where it projects onto [u]. *)
    lemma core
      : forall (t1 : Tuple),
          Tuple.Covered &s1 t1 ->
          Nat0.Fast.LessThanOrEqualTo
            (Nat0.Fast.add
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project (Menge.Sorted.convert.into.list &k1) (t1 ++ t2)%list) &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (t1 ++ t2)%list))
                  &m2))
              (Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u))
                (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) .
                        Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (t1 ++ t2)%list)
                      &m2)))))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u)).
    { intros t1 ht1.
      match
        (Ordered.equal_to Tuple.compare (Tuple.project (Menge.Sorted.convert.into.list &k1) &t1) &u)
      with | | end |- hq.
      - lemma ex
          : forall (t2 : Tuple),
              Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) (&t1 ++ t2)%list) &u))
                (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (&t1 ++ t2)%list)
              = Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (&t1 ++ t2)%list
              \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 &m2 = Nat0.Fast.Zero.
        { intro t2.
          match (&hc2 &t2) with | ht2 | hz2 end.
          - leibniz (separation.left (Menge.Sorted.convert.into.list &k1) &s2 &t1 &t2 &hk1 &ht2)
              in |- *.
            leibniz &hq in |- *.
            match (Nat0.Fast.multiplication.identity
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ &t2)%list)) with | l _ end.
            ipso (disjoin &l, _).
          - ipso (disjoin _, &hz2). }
        let proof c
          := (@Map.Sorted.Annotated.scaling.extensionality _ _ _ _ _
               Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
               _ _ &m2 &ex).
        leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _
                   &c) in |- *.
        let proof pb := partnering.left &s1 &s2 &a &b &k2 &m2 &t1 &ht1 &hc2 &ha &hb &hk2 &key2.
        match (&unit _ &pb) with | z | o end.
        + leibniz &z in |- *.
          ipso (Closure.Reflexive.reflexivity _).
        + leibniz &o in |- *.
          ipso (Closure.Reflexive.reflexivity _).
      - lemma zz
          : forall (t2 : Tuple),
              Nat0.Fast.mul
                (Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare
                      (Tuple.project (Menge.Sorted.convert.into.list &k1) (&t1 ++ t2)%list) &u))
                  (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ t2)%list))
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 &m2)
              = Nat0.Fast.Zero.
        { intro t2.
          match (&hc2 &t2) with | ht2 | hz2 end.
          - leibniz (separation.left (Menge.Sorted.convert.into.list &k1) &s2 &t1 &t2 &hk1 &ht2)
              in |- *.
            leibniz &hq in |- *.
            ipso (refl _).
          - leibniz &hz2 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project (Menge.Sorted.convert.into.list &k1) (&t1 ++ &t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ &t2)%list))) with | _ z end.
            ipso &z. }
        leibniz (&vanished _ &m2 &zz) in |- *.
        ipso (Closure.Reflexive.reflexivity _). }
    lemma hper
      : forall (t1 : Tuple),
          Nat0.Fast.LessThanOrEqualTo
            (Nat0.Fast.add
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project (Menge.Sorted.convert.into.list &k1) (t1 ++ t2)%list) &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (t1 ++ t2)%list))
                  &m2))
              (Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u))
                (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) .
                        Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (t1 ++ t2)%list)
                      &m2)))))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u))
          \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1 &m1 = Nat0.Fast.Zero.
    { intro t1.
      match (&hc1 &t1) with | ht1 | hz1 end.
      - ipso (disjoin (&core &t1 &ht1), _).
      - ipso (disjoin _, &hz1). }
    ipso
      (marginalization.left
        (fun (t : Tuple) .
           Nat0.Fast.mul
             (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Ordered.equal_to Tuple.compare
                 (Tuple.project (Menge.Sorted.convert.into.list &k1) t) &u))
             (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Predicate.Comparison Comparator.EqualTo
                 (Operand.Attribute &a) (Operand.Attribute &b)) t))
        (fun (t1 : Tuple) .
           Nat0.Fast.mul
             (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Ordered.equal_to Tuple.compare
                 (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u))
             (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                 (Map.Sorted.Annotated.scale Nat0.Fast.mul
                   (fun (t2 : Tuple) .
                     Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                       (Predicate.Comparison Comparator.EqualTo
                         (Operand.Attribute &a) (Operand.Attribute &b))
                       (t1 ++ t2)%list)
                   &m2))))
        (fun (t1 : Tuple) .
           Ordered.equal_to Tuple.compare
             (Tuple.project (Menge.Sorted.convert.into.list &k1) t1) &u)
        &m1 &m2 &hper).
  }
  ipso (bounding &k1 _ &k1 &m1 (fun (u : Tuple) . u) &key1 &hle).
Qed.

(* A left join on [a = b] has the union of a key [k1] of its left side and
 * a key [k2] of its right side as a key. A tuple of the join projects onto
 * [k1] as its left part does and onto [k2] as its right part does; a tuple
 * of the left side kept without a partner reads [Null] on [k2], and is
 * kept so only when it meets no partner at all. [k1] names no attribute of
 * the right side, and [k2] none of the left.
 *)
(* Multiplicity.left_joining.union *)
Theorem union
  : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare)
      (a : Attribute) (b : Attribute) (k1 : Menge.Sorted Attribute.compare)
      (k2 : Menge.Sorted Attribute.compare)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple),
         Tuple.Covered s1 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m1 = Nat0.Fast.Zero) ->
      (forall (t : Tuple),
         Tuple.Covered s2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m2 = Nat0.Fast.Zero) ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k1 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s2 = false) ->
      (forall (x : Attribute),
         Menge.Sorted.convert.into.list k2 contains_member x ->
         Menge.Sorted.test.member (Attribute.alias x) s1 = false) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k1 m1 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k2 m2 ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Menge.Sorted.union k1 k2)
        (Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
          (Nat0.Fast.Positive Nat.Fast.Unity) a b m1 m2).
Proof.
  intros s1 s2 a b k1 k2 m1 m2 hc1 hc2 hk1 hk2 key1 key2.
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
    : forall (k : Nat0.Fast), Nat0.Fast.LessThanOrEqualTo k Nat0.Fast.Zero -> k = Nat0.Fast.Zero.
  { intros k h.
    simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | z | l end.
    - ipso &z.
    - simpl Nat0.Fast.LessThan in &l.
      match &l with | j z end.
      match (Nat0.Fast.addition.conicality _ _ &z) with | _ w end.
      ex &w quodlibet. }
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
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
      let proof s3
        := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
             &w &k &n).
      leibniz &s3 in |- *.
      ipso (&hw &k). }
    leibniz (@Map.Sorted.Annotated.sum.congruence _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _ _ _ &c)
      in |- *.
    ipso (Map.Sorted.Annotated.sum.emptiness Tuple.compare Nat0.Fast.add Nat0.Fast.Zero). }
  lemma sub1
    : forall (x : Attribute),
        Menge.Sorted.convert.into.list &k1 contains_member x ->
        Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2) contains_member x.
  { intros x hx.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
    modus aequans (Menge.Sorted.union.membership _ _ _), (disjoin &hm, _) |- hu.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hu |- g.
    ipso &g. }
  lemma hle
    : forall (u : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)))
              (Database.Relation.left_join Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                (Nat0.Fast.Positive Nat.Fast.Unity) &a &b &m1 &m2)))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
            (Tuple.project (Menge.Sorted.convert.into.list &k1) u)
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1)).
  { intro u.
    leibniz
      (opening (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)))
        &u &a &b &m1 &m2)
      in |- *.
    leibniz
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        (Tuple.project (Menge.Sorted.convert.into.list &k1)) &m1
        (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))
      in |- *.
    lemma core
      : forall (t1 : Tuple),
          Tuple.Covered &s1 t1 ->
          Nat0.Fast.LessThanOrEqualTo
            (Nat0.Fast.add
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (t1 ++ t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (t1 ++ t2)%list))
                  &m2))
              (Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t1)
                    &u))
                (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) .
                        Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (t1 ++ t2)%list)
                      &m2)))))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1)
                (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))).
    { intros t1 ht1.
      match
        (Ordered.equal_to Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &k1) &t1)
          (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))
      with | | end |- hq.
      - (* The join part is below what the right side counts at the part of
         * [u] on [k2], and below the partners of [t1]. *)
        lemma sb1
          : Nat0.Fast.LessThanOrEqualTo
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (&t1 ++ t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ t2)%list))
                  &m2))
              (Nat0.Fast.Positive Nat.Fast.Unity).
        { lemma pt
            : forall (t2 : Tuple),
                Nat0.Fast.LessThanOrEqualTo
                  (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t3 : Tuple) .
                        Nat0.Fast.mul
                          (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                            (Ordered.equal_to Tuple.compare
                              (Tuple.project
                                (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                                (&t1 ++ t3)%list)
                              &u))
                          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                            (Predicate.Comparison Comparator.EqualTo
                              (Operand.Attribute &a) (Operand.Attribute &b))
                            (&t1 ++ t3)%list))
                      &m2))
                  (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t3 : Tuple) .
                        Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Ordered.equal_to Tuple.compare
                            (Tuple.project (Menge.Sorted.convert.into.list &k2) t3)
                            (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)))
                      &m2)).
          { intro t2.
            leibniz
              (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
                (fun (t3 : Tuple) .
                  Nat0.Fast.mul
                    (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Ordered.equal_to Tuple.compare
                        (Tuple.project
                          (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                          (&t1 ++ t3)%list)
                        &u))
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ t3)%list))
                &t2 &m2),
              (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
                (fun (t3 : Tuple) .
                  Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare
                      (Tuple.project (Menge.Sorted.convert.into.list &k2) t3)
                      (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)))
                &t2 &m2)
              in |- *.
            match (&hc2 &t2) with | ht2 | hz2 end.
            - match
                (Ordered.equal_to Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                    (&t1 ++ &t2)%list)
                  &u)
              with | | end |- he.
              + let proof e
                  := (modus aequans
                       (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                         (Tuple.project
                           (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                           (&t1 ++ &t2)%list)
                         &u),
                       &he).
                match (splitting &s1 &s2 &k1 &k2 &t1 &t2 &u &ht1 &ht2 &hk1 &hk2 &e) with
                | _ e2 end.
                leibniz &e2 in |- *.
                leibniz
                  (modus aequans
                    (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                      (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)
                      (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)),
                    (refl _))
                  in |- *.
                simpl Predicate.indicator in |- *.
                match
                  (Kleene3.test.true
                    (Predicate.evaluate
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ &t2)%list))
                with | | end |- hx.
                * ipso (Closure.Reflexive.reflexivity _).
                * ipso (&bottom _).
              + ipso (&bottom _).
            - leibniz &hz2 in |- *.
              match (Nat0.Fast.multiplication.annihilation
                      (Nat0.Fast.mul
                        (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Ordered.equal_to Tuple.compare
                            (Tuple.project
                              (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                              (&t1 ++ &t2)%list)
                            &u))
                        (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (&t1 ++ &t2)%list))) with | _ z end.
              leibniz &z in |- *.
              ipso (&bottom _). }
          let proof mono
            := (@Map.Sorted.Annotated.sum.monotonicity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
                 Nat0.Fast.LessThanOrEqualTo _ _ (&bottom Nat0.Fast.Zero) &accumulation &pt).
          let proof sp
            := (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
                 Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
                 (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2
                 (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)).
          leibniz (symm &sp) in &mono.
          let proof key2' := &key2.
          simpl Database.Relation.Key in &key2'.
          simpl Map.Sorted.Annotated.Coincident in &key2'.
          let proof kw := (&key2' (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)).
          leibniz
            (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
              (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
              (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)
              (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2)
              &h0)
            in &kw.
          simpl Support.indicator in &kw.
          match
            (Support.test Nat0.Fast.Zero
              (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
                (Tuple.project (Menge.Sorted.convert.into.list &k2) &u)
                (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                  (Tuple.project (Menge.Sorted.convert.into.list &k2)) &m2)))
          with | | end |- ht.
          + simpl Support.iverson in &kw.
            leibniz &kw in &mono.
            ipso &mono.
          + simpl Support.iverson in &kw.
            leibniz &kw in &mono.
            leibniz (&null _ &mono) in |- *.
            ipso (&bottom _). }
        lemma sb2
          : Nat0.Fast.LessThanOrEqualTo
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (&t1 ++ t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ t2)%list))
                  &m2))
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ t2)%list)
                  &m2)).
        { lemma pt
            : forall (t2 : Tuple),
                Nat0.Fast.LessThanOrEqualTo
                  (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t3 : Tuple) .
                        Nat0.Fast.mul
                          (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                            (Ordered.equal_to Tuple.compare
                              (Tuple.project
                                (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                                (&t1 ++ t3)%list)
                              &u))
                          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                            (Predicate.Comparison Comparator.EqualTo
                              (Operand.Attribute &a) (Operand.Attribute &b))
                            (&t1 ++ t3)%list))
                      &m2))
                  (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t3 : Tuple) .
                        Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (&t1 ++ t3)%list)
                      &m2)).
          { intro t2.
            leibniz
              (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
                (fun (t3 : Tuple) .
                  Nat0.Fast.mul
                    (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Ordered.equal_to Tuple.compare
                        (Tuple.project
                          (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                          (&t1 ++ t3)%list)
                        &u))
                    (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                      (Predicate.Comparison Comparator.EqualTo
                        (Operand.Attribute &a) (Operand.Attribute &b))
                      (&t1 ++ t3)%list))
                &t2 &m2),
              (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
                (fun (t3 : Tuple) .
                  Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ t3)%list)
                &t2 &m2)
              in |- *.
            lemma gen
              : forall (bb : Bool) (x : Nat0.Fast) (n : Nat0.Fast),
                  Nat0.Fast.LessThanOrEqualTo
                    (Nat0.Fast.mul
                      (Nat0.Fast.mul
                        (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) bb) x)
                      n)
                    (Nat0.Fast.mul x n).
            { intros bb x n.
              match &bb with | | end.
              - simpl Support.iverson in |- *.
                match (Nat0.Fast.multiplication.identity &x) with | l _ end.
                leibniz &l in |- *.
                ipso (Closure.Reflexive.reflexivity _).
              - ipso (&bottom _). }
            ipso (&gen _ _ _). }
          ipso
            (@Map.Sorted.Annotated.sum.monotonicity _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
              Nat0.Fast.LessThanOrEqualTo _ _ (&bottom Nat0.Fast.Zero) &accumulation &pt). }
        simpl Support.complement.indicator in |- *.
        match
          (Support.test Nat0.Fast.Zero
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t2 : Tuple) .
                  Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ t2)%list)
                &m2)))
        with | | end |- hp.
        + (* Partners: no unmatched copy of [t1]. *)
          lemma fin
            : Nat0.Fast.LessThanOrEqualTo
                (Nat0.Fast.add
                  (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) .
                        Nat0.Fast.mul
                          (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                            (Ordered.equal_to Tuple.compare
                              (Tuple.project
                                (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                                (&t1 ++ t2)%list)
                              &u))
                          (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                            (Predicate.Comparison Comparator.EqualTo
                              (Operand.Attribute &a) (Operand.Attribute &b))
                            (&t1 ++ t2)%list))
                      &m2))
                  Nat0.Fast.Zero)
                (Nat0.Fast.Positive Nat.Fast.Unity).
          { match (Nat0.Fast.addition.identity
                    (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                      (Map.Sorted.Annotated.scale Nat0.Fast.mul
                        (fun (t2 : Tuple) .
                          Nat0.Fast.mul
                            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                              (Ordered.equal_to Tuple.compare
                                (Tuple.project
                                  (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                                  (&t1 ++ t2)%list)
                                &u))
                            (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                              (Predicate.Comparison Comparator.EqualTo
                                (Operand.Attribute &a) (Operand.Attribute &b))
                              (&t1 ++ t2)%list))
                        &m2))) with | _ r end.
            leibniz &r in |- *.
            ipso &sb1. }
          match
            (Ordered.equal_to Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) &t1) &u)
          with | | end |- hi.
          * ipso &fin.
          * ipso &fin.
        + (* No partner: the join part is zero. *)
          modus aequans (Support.testing.refutation _ _), &hp |- hz.
          leibniz &hz in &sb2.
          leibniz (&null _ &sb2) in |- *.
          match
            (Ordered.equal_to Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) &t1) &u)
          with | | end |- hi.
          * ipso (Closure.Reflexive.reflexivity _).
          * ipso (&bottom _).
      - lemma zz
          : forall (t2 : Tuple),
              Nat0.Fast.mul
                (Nat0.Fast.mul
                  (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare
                      (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                        (&t1 ++ t2)%list)
                      &u))
                  (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (&t1 ++ t2)%list))
                (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t2 &m2)
              = Nat0.Fast.Zero.
        { intro t2.
          match (&hc2 &t2) with | ht2 | hz2 end.
          - match
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                  (&t1 ++ &t2)%list)
                &u)
            with | | end |- he.
            + let proof e
                := (modus aequans
                     (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                       (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                         (&t1 ++ &t2)%list)
                       &u),
                     &he).
              match (splitting &s1 &s2 &k1 &k2 &t1 &t2 &u &ht1 &ht2 &hk1 &hk2 &e) with | e1 _ end.
              leibniz &e1 in &hq.
              leibniz
                (modus aequans
                  (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) &u)
                    (Tuple.project (Menge.Sorted.convert.into.list &k1) &u)),
                  (refl _))
                in &hq.
              ex &hq quodlibet.
            + ipso (refl _).
          - leibniz &hz2 in |- *.
            match (Nat0.Fast.multiplication.annihilation
                    (Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (&t1 ++ &t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (&t1 ++ &t2)%list))) with | _ z end.
            ipso &z. }
        leibniz (&vanished _ &m2 &zz) in |- *.
        (* [t1] itself does not project onto [u], since its part on [k1]
         * differs from that of [u]. *)
        match
          (Ordered.equal_to Tuple.compare
            (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) &t1) &u)
        with | | end |- hi.
        + let proof e
            := (modus aequans
                 (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                   (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) &t1)
                   &u),
                 &hi).
          let proof r := restriction _ _ &t1 &sub1.
          leibniz &e in &r.
          leibniz &r in &hq.
          leibniz
            (modus aequans
              (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                (Tuple.project (Menge.Sorted.convert.into.list &k1) &t1)
                (Tuple.project (Menge.Sorted.convert.into.list &k1) &t1)),
              (refl _))
            in &hq.
          ex &hq quodlibet.
        + ipso (Closure.Reflexive.reflexivity _). }
    lemma hper
      : forall (t1 : Tuple),
          Nat0.Fast.LessThanOrEqualTo
            (Nat0.Fast.add
              (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                (Map.Sorted.Annotated.scale Nat0.Fast.mul
                  (fun (t2 : Tuple) .
                    Nat0.Fast.mul
                      (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Ordered.equal_to Tuple.compare
                          (Tuple.project
                            (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2))
                            (t1 ++ t2)%list)
                          &u))
                      (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                        (Predicate.Comparison Comparator.EqualTo
                          (Operand.Attribute &a) (Operand.Attribute &b))
                        (t1 ++ t2)%list))
                  &m2))
              (Nat0.Fast.mul
                (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare
                    (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t1)
                    &u))
                (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                    (Map.Sorted.Annotated.scale Nat0.Fast.mul
                      (fun (t2 : Tuple) .
                        Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                          (Predicate.Comparison Comparator.EqualTo
                            (Operand.Attribute &a) (Operand.Attribute &b))
                          (t1 ++ t2)%list)
                      &m2)))))
            (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare
                (Tuple.project (Menge.Sorted.convert.into.list &k1) t1)
                (Tuple.project (Menge.Sorted.convert.into.list &k1) &u)))
          \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t1 &m1 = Nat0.Fast.Zero.
    { intro t1.
      match (&hc1 &t1) with | ht1 | hz1 end.
      - ipso (disjoin (&core &t1 &ht1), _).
      - ipso (disjoin _, &hz1). }
    ipso
      (marginalization.left
        (fun (t : Tuple) .
           Nat0.Fast.mul
             (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Ordered.equal_to Tuple.compare
                 (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t)
                 &u))
             (Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Predicate.Comparison Comparator.EqualTo
                 (Operand.Attribute &a) (Operand.Attribute &b)) t))
        (fun (t1 : Tuple) .
           Nat0.Fast.mul
             (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Ordered.equal_to Tuple.compare
                 (Tuple.project (Menge.Sorted.convert.into.list (Menge.Sorted.union &k1 &k2)) t1)
                 &u))
             (Support.complement.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                 (Map.Sorted.Annotated.scale Nat0.Fast.mul
                   (fun (t2 : Tuple) .
                     Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                       (Predicate.Comparison Comparator.EqualTo
                         (Operand.Attribute &a) (Operand.Attribute &b))
                       (t1 ++ t2)%list)
                   &m2))))
        (fun (t1 : Tuple) .
           Ordered.equal_to Tuple.compare
             (Tuple.project (Menge.Sorted.convert.into.list &k1) t1)
             (Tuple.project (Menge.Sorted.convert.into.list &k1) &u))
        &m1 &m2 &hper).
  }
  ipso
    (bounding (Menge.Sorted.union &k1 &k2) _ &k1 &m1
      (fun (u : Tuple) . Tuple.project (Menge.Sorted.convert.into.list &k1) u) &key1 &hle).
Qed.

End left_joining. (* Multiplicity.left_joining *)

(* Weighting a relation by zero or one lowers every count: each count is
 * kept or set to zero. A filter and a semijoin weight so.
 *)
(* Multiplicity.lowering *)
Theorem lowering
  : forall (w : Tuple -> Nat0.Fast) (m : Database.Relation.T Nat0.Fast),
      (forall (t : Tuple), w t = Nat0.Fast.Zero \/ w t = Nat0.Fast.Positive Nat.Fast.Unity) ->
      forall (t : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
            (Map.Sorted.Annotated.scale Nat0.Fast.mul w m))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m).
Proof.
  intros w m hw t.
  leibniz
    (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
      Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
      &w &t &m)
    in |- *.
  match (&hw &t) with | z | o end.
  - leibniz &z in |- *.
    mutatis mutandis in |- *.
    ipso (Nat0.order.bottom _).
  - leibniz &o in |- *.
    match (Nat0.Fast.multiplication.identity (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t &m))
    with | l _ end.
    leibniz &l in |- *.
    ipso (Closure.Reflexive.reflexivity _).
Qed.

(* The indicator of a relation counts each tuple at most as often as the
 * relation does: once where the relation holds it, and zero elsewhere.
 * [Distinct] gives such a relation.
 *)
(* Multiplicity.indication *)
Theorem indication
  : forall (m : Database.Relation.T Nat0.Fast) (t : Tuple),
      Nat0.Fast.LessThanOrEqualTo
        (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) m))
        (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t m).
Proof.
  intros m t.
  modus aequans
    (@Support.indicator.specification _ Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      (Nat0.Fast.Positive Nat.Fast.Unity) _ _ Nat0.Fast.Zero),
    (refl Nat0.Fast.Zero) |- h0.
  leibniz
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &t &m &h0)
    in |- *.
  simpl Support.indicator in |- *.
  match
    (Support.test Nat0.Fast.Zero (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &t &m))
  with | | end |- ht.
  - lemma pos
      : forall (x : Nat0.Fast),
          ~ (x = Nat0.Fast.Zero) ->
          Nat0.Fast.LessThanOrEqualTo (Nat0.Fast.Positive Nat.Fast.Unity) x.
    { intros x hn.
      match &x with | | p end.
      - ex (&hn (refl Nat0.Fast.Zero)) quodlibet.
      - mutatis mutandis in |- *.
        ipso (Nat0.order.succession _ _ (Nat0.positive.order.positivity _)). }
    modus aequans (Support.testing.reflection _ _), &ht |- hn.
    ipso (&pos _ &hn).
  - modus aequans (Support.testing.refutation _ _), &ht |- hz.
    leibniz &hz in |- *.
    ipso (Closure.Reflexive.reflexivity _).
Qed.

(* Every key that [keys] gives an expression is a key of what the
 * expression evaluates to, on every database that fits the signature [s]
 * and whose records are under the name of their relation, as long as the
 * expression is separated. By induction over the expression, each rule of
 * [keys] by its own law: a scan by [renaming]; a filter and a semijoin by
 * [domination] and [lowering]; a join by [joining]; an aggregate by
 * [aggregation]; a projection by [projection]; [Distinct] by
 * [distinction], or by [domination] and [indication]; a left join by
 * [left_joining].
 *)
(* Multiplicity.soundness *)
Theorem soundness
  : forall (s : Signature) (d : Database Nat0.Fast) (e : Expression)
      (k : Menge.Sorted Attribute.compare),
      Database.Fits Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) s d ->
      Database.Aliased Nat0.Fast.Zero d ->
      test.separated e = true ->
      keys s e contains_member k ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) k
        (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
          (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d e).
Proof.
  intros s d e.
  lemma parts
    : forall (x1 : Bool) (x2 : Bool) (x3 : Bool) (x4 : Bool) (x5 : Bool),
        (x1 && x2 && x3 && x4 && x5)%bool = true ->
        x1 = true /\ x2 = true /\ x3 = true /\ x4 = true /\ x5 = true.
  { intros x1 x2 x3 x4 x5 h.
    modus aequans (Bool.conjunction.truth.specification _ _), &h |- h1.
    match &h1 with | h1' g5 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &h1' |- h2.
    match &h2 with | h2' g4 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &h2' |- h3.
    match &h3 with | h3' g3 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &h3' |- h4.
    match &h4 with | g1 g2 end.
    ipso (conjoin &g1, (conjoin &g2, (conjoin &g3, (conjoin &g4, &g5)))). }
  lemma neg : forall (x : Bool), Bool.negate x = true -> x = false.
  { intros x h.
    match &x with | | end.
    - simpl in &h.
      ex &h quodlibet.
    - ipso (refl _). }
  lemma apart
    : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare),
        Menge.Sorted.test.included (Menge.Sorted.intersection s1 s2)
          (Menge.Sorted.empty Ascii.String.compare) = true ->
        forall (y : Ascii.String),
          Menge.Sorted.test.member y s1 = true -> Menge.Sorted.test.member y s2 = false.
  { intros s1 s2 hi y hy.
    match (Menge.Sorted.test.member &y &s2) with | | end |- hy2.
    - modus aequans (Menge.Sorted.intersection.membership _ _ _), (conjoin &hy, &hy2) |- hm.
      modus aequans (Menge.Sorted.inclusion.reflection _ _), &hi |- hr.
      let proof he := &hr &y &hm.
      leibniz (Menge.Sorted.emptiness Ascii.String.compare &y) in &he.
      ex &he quodlibet.
    - ipso (refl _). }
  lemma apart'
    : forall (s1 : Menge.Sorted Ascii.String.compare) (s2 : Menge.Sorted Ascii.String.compare),
        Menge.Sorted.test.included (Menge.Sorted.intersection s1 s2)
          (Menge.Sorted.empty Ascii.String.compare) = true ->
        forall (y : Ascii.String),
          Menge.Sorted.test.member y s2 = true -> Menge.Sorted.test.member y s1 = false.
  { intros s1 s2 hi y hy.
    match (Menge.Sorted.test.member &y &s1) with | | end |- hy1.
    - let proof c := &apart &s1 &s2 &hi &y &hy1.
      leibniz &c in &hy.
      ex &hy quodlibet.
    - ipso (refl _). }
  lemma one
    : forall (c : Menge.Sorted Attribute.compare) (x0 : Attribute),
        Menge.Sorted.test.included c
          (Menge.Sorted.insert x0 (Menge.Sorted.empty Attribute.compare)) = true ->
        forall (x : Attribute), Menge.Sorted.convert.into.list c contains_member x -> x = x0.
  { intros c x0 hi x hx.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
    modus aequans (Menge.Sorted.inclusion.reflection _ _), &hi |- hr.
    let proof hm' := &hr &x &hm.
    modus aequans (Menge.Sorted.insertion.membership _ _ _), &hm' |- hd.
    match &hd with | e0 | f end.
    - ipso &e0.
    - leibniz (Menge.Sorted.emptiness Attribute.compare &x) in &f.
      ex &f quodlibet. }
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
  - intros k hf hal hsp hk.
    simpl keys in &hk.
    match (Signature.find &r &s) with | | rel end |- ef.
    + simpl in &hk.
      ex &hk quodlibet.
    + match (Signature.Relation.key &rel) with | | c end |- ec.
      * simpl in &hk.
        ex &hk quodlibet.
      * lemma ek
          : k = Menge.Sorted.insert (Product.introduction &a &c) (Menge.Sorted.empty Attribute.compare)
            \/ Falsum.
        { ipso &hk. }
        match &ek with | ek' | f end.
        -- leibniz &ek' in |- *.
           ipso (renaming &r &a &c (&d &r) (&hal &r) (&hf &r &rel &c &ef &ec)).
        -- ex &f quodlibet.
  - intros k hf hal hsp hk.
    lemma hw
      : forall (t : Tuple),
          Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) &p t = Nat0.Fast.Zero
          \/ Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) &p t
             = Nat0.Fast.Positive Nat.Fast.Unity.
    { intro t.
      simpl Predicate.indicator in |- *.
      match (Kleene3.test.true (Predicate.evaluate &p &t)) with | | end.
      - ipso (disjoin _, (refl _)).
      - ipso (disjoin (refl _), _). }
    ipso (domination &k _ _ (lowering _ _ &hw) (&IH &k &hf &hal &hsp &hk)).
  - intros k hf hal hsp hk.
    match (&parts _ _ _ _ _ &hsp) with | sep1 g2 end.
    match &g2 with | sep2 g3 end.
    match &g3 with | hinc g4 end.
    match &g4 with | hna hnb end.
    let proof ha := &neg _ &hna.
    let proof hb := &neg _ &hnb.
    let proof hc1 := aliases.coverage &d &e1.
    let proof hc2 := aliases.coverage &d &e2.
    lemma cover1
      : forall (k1 : Menge.Sorted Attribute.compare),
          keys &s &e1 contains_member k1 ->
          forall (x : Attribute),
            Menge.Sorted.convert.into.list k1 contains_member x ->
            Menge.Sorted.test.member (Attribute.alias x) (aliases &e2) = false.
    { intros k1 hk1 x hx.
      modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
      ipso (&apart _ _ &hinc _ (keys.coverage &s &e1 &k1 &x &hk1 &hm)). }
    lemma cover2
      : forall (k2 : Menge.Sorted Attribute.compare),
          keys &s &e2 contains_member k2 ->
          forall (x : Attribute),
            Menge.Sorted.convert.into.list k2 contains_member x ->
            Menge.Sorted.test.member (Attribute.alias x) (aliases &e1) = false.
    { intros k2 hk2 x hx.
      modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
      ipso (&apart' _ _ &hinc _ (keys.coverage &s &e2 &k2 &x &hk2 &hm)). }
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
    modus aequans (List.membership.distributivity.over.concatenation _ _ _), &hk' |- hk1.
    match &hk1 with | hA | hBC end.
    + match
        (List.filter
          (fun (key : Menge.Sorted Attribute.compare) .
             Menge.Sorted.test.included key
               (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
          (keys &s &e2))
      with | | k2 rest end |- ef.
      * simpl in &hA.
        ex &hA quodlibet.
      * lemma hA' : keys &s &e1 contains_member k.
        { ipso &hA. }
        lemma hm
          : List.filter
              (fun (key : Menge.Sorted Attribute.compare) .
                 Menge.Sorted.test.included key
                   (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
              (keys &s &e2) contains_member k2.
        { leibniz &ef in |- *.
          ipso (disjoin (refl &k2), _). }
        modus aequans (List.filtering.specification _ _ _), &hm |- hf2.
        match &hf2 with | hk2 hi2 end.
        ipso
          (joining.left (aliases &e1) (aliases &e2) &a &b &k &k2 _ _
            &hc1 &hc2 &ha &hb (&cover1 &k &hA') (&one &k2 &b &hi2)
            (&IH1 &k &hf &hal &sep1 &hA') (&IH2 &k2 &hf &hal &sep2 &hk2)).
    + modus aequans (List.membership.distributivity.over.concatenation _ _ _), &hBC |- hk2.
      match &hk2 with | hB | hC end.
      * modus aequans (List.binding.membership _ _ _), &hB |- hb'.
        match &hb' with | k1 hb'' end.
        match &hb'' with | hk1' hm end.
        modus aequans (List.mapping.membership.specification _ _ _), &hm |- hm'.
        match &hm' with | k2 hm'' end.
        match &hm'' with | hk2' ek end.
        leibniz &ek in |- *.
        ipso
          (joining.union (aliases &e1) (aliases &e2) &a &b &k1 &k2 _ _
            &hc1 &hc2 (&cover1 &k1 &hk1') (&cover2 &k2 &hk2')
            (&IH1 &k1 &hf &hal &sep1 &hk1') (&IH2 &k2 &hf &hal &sep2 &hk2')).
      * match
          (List.filter
            (fun (key : Menge.Sorted Attribute.compare) .
               Menge.Sorted.test.included key
                 (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare)))
            (keys &s &e1))
        with | | k1 rest end |- ef.
        -- simpl in &hC.
           ex &hC quodlibet.
        -- lemma hC' : keys &s &e2 contains_member k.
           { ipso &hC. }
           lemma hm
             : List.filter
                 (fun (key : Menge.Sorted Attribute.compare) .
                    Menge.Sorted.test.included key
                      (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare)))
                 (keys &s &e1) contains_member k1.
           { leibniz &ef in |- *.
             ipso (disjoin (refl &k1), _). }
           modus aequans (List.filtering.specification _ _ _), &hm |- hf1.
           match &hf1 with | hk1 hi1 end.
           ipso
             (joining.right (aliases &e1) (aliases &e2) &a &b &k1 &k _ _
               &hc1 &hc2 &ha &hb (&one &k1 &a &hi1) (&cover2 &k &hC')
               (&IH1 &k1 &hf &hal &sep1 &hk1) (&IH2 &k &hf &hal &sep2 &hC')).
  - intros k hf hal hsp hk.
    lemma ek : k = Menge.Sorted.convert.from.list Attribute.compare &ks \/ Falsum.
    { ipso &hk. }
    match &ek with | ek' | f end.
    + leibniz &ek' in |- *.
      ipso (aggregation &ks &gs _).
    + ex &f quodlibet.
  - intros k hf hal hsp hk.
    lemma hk'
      : List.filter
          (fun (key : Menge.Sorted Attribute.compare) .
             Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare &c))
          (keys &s &e') contains_member k.
    { ipso &hk. }
    modus aequans (List.filtering.specification _ _ _), &hk' |- hf'.
    match &hf' with | hk'' hi end.
    ipso (projection &k &c _ &hi (&IH &k &hf &hal &hsp &hk'')).
  - intros k hf hal hsp hk.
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
    + ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk)).
    + ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk)).
    + ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk)).
    + ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk)).
    + lemma ek
        : k = Menge.Sorted.convert.from.list Attribute.compare &c
          \/ keys &s (Expression.Project &c &e'') contains_member k.
      { ipso &hk. }
      match &ek with | ek' | hk' end.
      * leibniz &ek' in |- *.
        ipso (distinction &c _).
      * ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk')).
    + ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk)).
    + ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk)).
    + ipso (domination &k _ _ (indication _) (&IH &k &hf &hal &hsp &hk)).
  - intros k hf hal hsp hk.
    lemma hw
      : forall (t1 : Tuple),
          Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
            (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul
                (fun (t2 : Tuple) .
                  Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (t1 ++ t2)%list)
                (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                  (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e2)))
          = Nat0.Fast.Zero
          \/ Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
               (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
                 (Map.Sorted.Annotated.scale Nat0.Fast.mul
                   (fun (t2 : Tuple) .
                     Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                       (Predicate.Comparison Comparator.EqualTo
                         (Operand.Attribute &a) (Operand.Attribute &b))
                       (t1 ++ t2)%list)
                   (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                     (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e2)))
             = Nat0.Fast.Positive Nat.Fast.Unity.
    { intro t1.
      simpl Support.indicator in |- *.
      match
        (Support.test Nat0.Fast.Zero
          (Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (t2 : Tuple) .
                Predicate.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (&t1 ++ t2)%list)
              (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate &d &e2))))
      with | | end.
      - ipso (disjoin _, (refl _)).
      - ipso (disjoin (refl _), _). }
    ipso (domination &k _ _ (lowering _ _ &hw) (&IH1 &k &hf &hal &hsp &hk)).
  - intros k hf hal hsp hk.
    match (&parts _ _ _ _ _ &hsp) with | sep1 g2 end.
    match &g2 with | sep2 g3 end.
    match &g3 with | hinc g4 end.
    match &g4 with | hna hnb end.
    let proof ha := &neg _ &hna.
    let proof hb := &neg _ &hnb.
    let proof hc1 := aliases.coverage &d &e1.
    let proof hc2 := aliases.coverage &d &e2.
    lemma cover1
      : forall (k1 : Menge.Sorted Attribute.compare),
          keys &s &e1 contains_member k1 ->
          forall (x : Attribute),
            Menge.Sorted.convert.into.list k1 contains_member x ->
            Menge.Sorted.test.member (Attribute.alias x) (aliases &e2) = false.
    { intros k1 hk1 x hx.
      modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
      ipso (&apart _ _ &hinc _ (keys.coverage &s &e1 &k1 &x &hk1 &hm)). }
    lemma cover2
      : forall (k2 : Menge.Sorted Attribute.compare),
          keys &s &e2 contains_member k2 ->
          forall (x : Attribute),
            Menge.Sorted.convert.into.list k2 contains_member x ->
            Menge.Sorted.test.member (Attribute.alias x) (aliases &e1) = false.
    { intros k2 hk2 x hx.
      modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
      ipso (&apart' _ _ &hinc _ (keys.coverage &s &e2 &k2 &x &hk2 &hm)). }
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
    modus aequans (List.membership.distributivity.over.concatenation _ _ _), &hk' |- hk1.
    match &hk1 with | hA | hB end.
    + match
        (List.filter
          (fun (key : Menge.Sorted Attribute.compare) .
             Menge.Sorted.test.included key
               (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
          (keys &s &e2))
      with | | k2 rest end |- ef.
      * simpl in &hA.
        ex &hA quodlibet.
      * lemma hA' : keys &s &e1 contains_member k.
        { ipso &hA. }
        lemma hm
          : List.filter
              (fun (key : Menge.Sorted Attribute.compare) .
                 Menge.Sorted.test.included key
                   (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
              (keys &s &e2) contains_member k2.
        { leibniz &ef in |- *.
          ipso (disjoin (refl &k2), _). }
        modus aequans (List.filtering.specification _ _ _), &hm |- hf2.
        match &hf2 with | hk2 hi2 end.
        ipso
          (left_joining.left (aliases &e1) (aliases &e2) &a &b &k &k2 _ _
            &hc1 &hc2 &ha &hb (&cover1 &k &hA') (&one &k2 &b &hi2)
            (&IH1 &k &hf &hal &sep1 &hA') (&IH2 &k2 &hf &hal &sep2 &hk2)).
    + modus aequans (List.binding.membership _ _ _), &hB |- hb'.
      match &hb' with | k1 hb'' end.
      match &hb'' with | hk1' hm end.
      modus aequans (List.mapping.membership.specification _ _ _), &hm |- hm'.
      match &hm' with | k2 hm'' end.
      match &hm'' with | hk2' ek end.
      leibniz &ek in |- *.
      ipso
        (left_joining.union (aliases &e1) (aliases &e2) &a &b &k1 &k2 _ _
          &hc1 &hc2 (&cover1 &k1 &hk1') (&cover2 &k2 &hk2')
          (&IH1 &k1 &hf &hal &sep1 &hk1') (&IH2 &k2 &hf &hal &sep2 &hk2')).
Qed.

(* A set of attributes that holds a key is a key too: two tuples that
 * agree on the larger set agree on the key, so the projection onto the
 * larger set counts a tuple at most as often as the projection onto the
 * key counts its part, which is at most once.
 *)
(* Multiplicity.inclusion *)
Theorem inclusion
  : forall (b : Menge.Sorted Attribute.compare) (u : Menge.Sorted Attribute.compare)
      (m : Database.Relation.T Nat0.Fast),
      Menge.Sorted.test.included b u = true ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) b m ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) u m.
Proof.
  intros b u m hb hk.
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
  (* A pushforward along [h] collects at [h w] at least what [n] holds at
   * [w]: the count at [w] is one term of the sum there. *)
  lemma collection
    : forall (h : Tuple -> Tuple) (n : Database.Relation.T Nat0.Fast) (w : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero w n)
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero (h w)
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h n)).
  { intros h n w.
    leibniz
      (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
        Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
        &h &n (&h &w))
      in |- *.
    lemma here : Ordered.equal_to Tuple.compare (&h &w) (&h &w) = true.
    { modus aequans
        (@Ordered.comparison.equality.reflection _ Tuple.compare _ _ (&h &w) (&h &w)),
        (refl (&h &w)) |- r.
      ipso &r. }
    lemma point
      : Map.Sorted.Annotated.annotation Nat0.Fast.Zero &w &n
        = Map.Sorted.Annotated.annotation Nat0.Fast.Zero &w
            (Map.Sorted.Annotated.scale Nat0.Fast.mul
              (fun (k : Tuple) .
                Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                  (Ordered.equal_to Tuple.compare (&h k) (&h &w)))
              &n).
    { leibniz
        (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (k : Tuple) .
            Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Ordered.equal_to Tuple.compare (&h k) (&h &w)))
          &w &n)
        in |- *.
      simpl in |- *.
      leibniz &here in |- *.
      simpl Support.iverson in |- *.
      match
        (Nat0.Fast.multiplication.identity (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &w &n))
      with | l _ end.
      ipso (symm &l). }
    leibniz &point in |- *.
    ipso
      (@Map.Sorted.Annotated.sum.bound _ _ _ _ _ Nat0.Fast.add Nat0.Fast.Zero _
        Nat0.Fast.LessThanOrEqualTo _ &w (fun (a : Nat0.Fast) . Closure.Reflexive.reflexivity a)
        &bottom &accumulation). }
  lemma hsub
    : forall (x : Attribute),
        Menge.Sorted.convert.into.list &b contains_member x ->
        Menge.Sorted.convert.into.list &u contains_member x.
  { intros x hx.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hx |- hm.
    modus aequans (Menge.Sorted.inclusion.reflection _ _), &hb |- hi.
    let proof hc := &hi &x &hm.
    modus aequans (Menge.Sorted.conversion.membership _ _), &hc |- g.
    ipso &g. }
  lemma he
    : forall (k : Tuple),
        Tuple.project (Menge.Sorted.convert.into.list &b)
          (Tuple.project (Menge.Sorted.convert.into.list &u) k)
        = Tuple.project (Menge.Sorted.convert.into.list &b) k
        \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero k &m = Nat0.Fast.Zero.
  { intro k.
    ipso (disjoin (restriction _ _ &k &hsub), _). }
  (* Projecting onto [u] and then onto [b] is projecting onto [b]. *)
  lemma same
    : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &b))
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project (Menge.Sorted.convert.into.list &u)) &m))
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (Tuple.project (Menge.Sorted.convert.into.list &b)) &m).
  { ipso
      (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _
        (@Map.Sorted.Annotated.pushing.forward.composition _ _ _ _ Tuple.compare _ _
          _ Tuple.compare _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (Tuple.project (Menge.Sorted.convert.into.list &u))
          (Tuple.project (Menge.Sorted.convert.into.list &b)) &m)
        (@Map.Sorted.Annotated.pushing.forward.extensionality _ _ _ _ _ _ Tuple.compare _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          (fun (k : Tuple) .
             Tuple.project (Menge.Sorted.convert.into.list &b)
               (Tuple.project (Menge.Sorted.convert.into.list &u) k))
          (Tuple.project (Menge.Sorted.convert.into.list &b)) &m &he)). }
  lemma hle
    : forall (w : Tuple),
        Nat0.Fast.LessThanOrEqualTo
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero w
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &u)) &m))
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero
            (Tuple.project (Menge.Sorted.convert.into.list &b) w)
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
              (Tuple.project (Menge.Sorted.convert.into.list &b)) &m)).
  { intro w.
    leibniz <- (&same (Tuple.project (Menge.Sorted.convert.into.list &b) &w)) in |- *.
    ipso (&collection _ _ &w). }
  ipso (bounding &u &m &b &m (Tuple.project (Menge.Sorted.convert.into.list &b)) &hk &hle).
Qed.

(* The attributes [u] are unique in [e]: they hold some key that [keys]
 * gives [e], so on every database that fits [s] the projection of [e]
 * onto [u] holds each tuple at most once.
 * [s] is the signature, [e] the expression and [u] the attributes. Holds
 * when a key of [keys s e] is included in [u].
 *)
(* Multiplicity.Unique *)
(* [Signature -> Expression -> Menge.Sorted Attribute.compare -> Prop] *)
Definition Unique := fun (s : Signature) (e : Expression) (u : Menge.Sorted Attribute.compare) .
  forsome (k : Menge.Sorted Attribute.compare),
    keys s e contains_member k /\ Menge.Sorted.test.included k u = true.

(* At-most-once counting. A query [Aggregate ks gs e] with the grain [x]
 * counts each key of its grain at most once within a group, on every
 * database that fits the signature, in one of two ways: the grain and the
 * grouping attributes are unique in the body, so the body projected onto
 * them is a set; or every aggregator is [MIN] or [MAX], which give the
 * same over the body as over its [Distinct]. The first is [soundness]
 * with [inclusion], the second [Aggregation.evaluation.support].
 *)
(* Multiplicity.uniqueness *)
Theorem uniqueness
  : forall (s : Signature) (d : Database Nat0.Fast) (ks : List Attribute) (gs : List Aggregator)
      (e : Expression) (x : Attribute),
      Database.Fits Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) s d ->
      Database.Aliased Nat0.Fast.Zero d ->
      test.separated e = true ->
      Unique s e (Menge.Sorted.convert.from.list Attribute.compare (List.Cons x ks))
      \/ (forall (g : Aggregator), gs contains_member g -> Aggregator.test.idempotent g = true) ->
      Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
        (Menge.Sorted.convert.from.list Attribute.compare (List.Cons x ks))
        (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
          (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d e)
      \/ ((forall (g : Aggregator), gs contains_member g -> Aggregator.test.idempotent g = true)
          /\ Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
               (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                 (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d
                 (Expression.Aggregate ks gs e))
               (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                 (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d
                 (Expression.Aggregate ks gs (Expression.Distinct e)))).
Proof.
  intros s d ks gs e x hf ha hp hu.
  match &hu with | hq | hi end.
  - match &hq with | k hk end.
    match &hk with | hm hn end.
    ipso (disjoin (inclusion &k _ _ &hn (soundness &s &d &e &k &hf &ha &hp &hm)), _).
  - (* [Expression.evaluate] of an aggregate over [Distinct e] is the
     * aggregate over the indicator of [e], which is what [support] states. *)
    ipso (disjoin _, (conjoin &hi, (Aggregation.evaluation.support &ks &gs _ &hi))).
Qed.

End Multiplicity. (* Multiplicity *)

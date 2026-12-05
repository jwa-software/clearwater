(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.
From Clearwater Require Import Database.
From Clearwater Require Import Expression.

Local Unset Elimination Schemes.

(* What [Aggregate] computes where an annotation is a count: the natural
 * numbers in binary, [Nat0.Fast]. Each aggregator adds up, in a monoid of
 * its own, what every tuple of a group contributes, as many times as the
 * tuple occurs.
 *)
Module Aggregation. (* Aggregation *)

(* The sum, in the monoid [op] with identity [e], of what the tuples of one
 * group contribute, each as often as it occurs: the tuples of [m] whose
 * attributes [ks] are [u], each giving [c] of itself [n] times when it
 * occurs [n] times.
 * [op] and [e] are the monoid, [c] the contribution of a tuple, [ks] the
 * attributes grouped by, [m] the relation and [u] the group. Returns the
 * sum, [e] for a group with no tuple.
 *)
(* Aggregation.total *)
(* [forall {A : Type}, (A -> A -> A) -> A -> (Tuple -> A) -> List Attribute ->
 *   Database.Relation.T Nat0.Fast -> Tuple -> A]
 *)
Definition total
  := fun {A : Type} (op : A -> A -> A) (e : A) (c : Tuple -> A) (ks : List Attribute)
      (m : Database.Relation.T Nat0.Fast) (u : Tuple) .
  Map.Sorted.Annotated.annotation e u
    (Map.Sorted.Annotated.accumulate op e (Tuple.project ks)
      (fun (t : Tuple) (n : Nat0.Fast) . Power.nat0.fast op e n (c t))
      m (Map.Sorted.empty Tuple.compare)).

(* The value of one aggregator over one group, as SQL gives it. [COUNT] of
 * every row counts the tuples; [COUNT] of an attribute counts those in
 * which the attribute is there and not [Null], so a group in which it is
 * [Null] throughout has the count zero. [SUM], [AVG], [MIN] and [MAX] pass
 * over [Null], and give [Null] where nothing is left: each adds up in a
 * monoid with an identity adjoined, [None], which stands for that. [AVG]
 * adds up a sum and a count together; the count of a value that is there
 * is positive, so the quotient needs no case for zero.
 * [g] is the aggregator, [ks] the attributes grouped by, [m] the relation
 * and [u] the group. Returns the value.
 *)
(* Aggregation.value *)
(* [Aggregator -> List Attribute -> Database.Relation.T Nat0.Fast -> Tuple -> Value] *)
Definition value
  := fun (g : Aggregator) (ks : List Attribute) (m : Database.Relation.T Nat0.Fast) (u : Tuple) .
  match g with
  | Aggregator.Count =>
      Value.Number
        (Rational.Fast.convert.from.bin.signed
          (Bin.Signed.convert.from.nat0.fast
            (total Nat0.Fast.add Nat0.Fast.Zero
              (fun (_ : Tuple) . Nat0.Fast.Positive Nat.Fast.Unity) ks m u)))
  | Aggregator.CountOf x =>
      Value.Number
        (Rational.Fast.convert.from.bin.signed
          (Bin.Signed.convert.from.nat0.fast
            (total Nat0.Fast.add Nat0.Fast.Zero
              (fun (t : Tuple) .
                match Tuple.find x t with
                | Some Value.Null => Nat0.Fast.Zero
                | Some _          => Nat0.Fast.Positive Nat.Fast.Unity
                | None            => Nat0.Fast.Zero
                end)
              ks m u)))
  | Aggregator.Sum x =>
      match total (Option.adjoin Rational.Fast.add) None
              (fun (t : Tuple) .
                match Tuple.find x t with
                | Some (Value.Number r) => Some r
                | _                     => None
                end)
              ks m u with
      | None   => Value.Null
      | Some r => Value.Number r
      end
  | Aggregator.Average x =>
      match total (Option.adjoin (Product.direct Rational.Fast.add Nat.Fast.add)) None
              (fun (t : Tuple) .
                match Tuple.find x t with
                | Some (Value.Number r) => Some (r, Nat.Fast.Unity)%prod
                | _                     => None
                end)
              ks m u with
      | None             => Value.Null
      | Some (s, k)%prod =>
          Value.Number
            (Rational.Fast.mul s (Rational.Fast.make (Bin.Signed.Positive Nat.Fast.Unity) k))
      end
  | Aggregator.Minimum x =>
      match total (Option.adjoin (Ordered.min Value.compare)) None
              (fun (t : Tuple) .
                match Tuple.find x t with
                | Some Value.Null => None
                | Some v          => Some v
                | None            => None
                end)
              ks m u with
      | None   => Value.Null
      | Some v => v
      end
  | Aggregator.Maximum x =>
      match total (Option.adjoin (Ordered.max Value.compare)) None
              (fun (t : Tuple) .
                match Tuple.find x t with
                | Some Value.Null => None
                | Some v          => Some v
                | None            => None
                end)
              ks m u with
      | None   => Value.Null
      | Some v => v
      end
  end.

(* The values of the aggregators over one group, as attributes: the [i]-th
 * named [i] under the empty table alias, which no relation of a query can
 * have, so that no attribute of a group is met again.
 * [i] is the number of the first aggregator, [gs] the aggregators, [ks]
 * the attributes grouped by, [m] the relation and [u] the group. Returns a
 * pair for each aggregator, in the order of [gs].
 *)
(* Aggregation.results *)
(* [Nat0.Fast -> List Aggregator -> List Attribute -> Database.Relation.T Nat0.Fast ->
 *   Tuple -> Tuple]
 *)
Fixpoint results (i : Nat0.Fast) (gs : List Aggregator) (ks : List Attribute)
  (m : Database.Relation.T Nat0.Fast) (u : Tuple) {struct gs} : Tuple :=
  match gs with
  | List.Nil        => List.Nil
  | List.Cons g gs' =>
      List.Cons
        (Product.introduction
          (Product.introduction (Ascii.String.convert.from.list List.Nil)
            (Ascii.String.convert.from.dec (Nat0.Fast.convert.into.dec i)))
          (value g ks m u))
        (results (Nat0.Fast.Positive (Nat0.Fast.successor i)) gs' ks m u)
  end.

(* What [Aggregate ks gs] computes on a relation of counts. With no
 * attribute to group by there is one group, and one tuple, even over a
 * relation with no tuple, as SQL gives one row with a count of zero. With
 * attributes, a group is the tuples that agree on them, and each group
 * that has a tuple gives one tuple: its attributes [ks] followed by the
 * values of [gs]. Each tuple of the result occurs once.
 * [ks] is the attributes grouped by, [gs] the aggregators and [m] the
 * relation. Returns the relation of the groups.
 *)
(* Aggregation.evaluate *)
(* [List Attribute -> List Aggregator -> Database.Relation.T Nat0.Fast ->
 *   Database.Relation.T Nat0.Fast]
 *)
Definition evaluate
  := fun (ks : List Attribute) (gs : List Aggregator) (m : Database.Relation.T Nat0.Fast) .
  match ks with
  | List.Nil      =>
      Map.Sorted.Annotated.singleton Tuple.compare
        (results (Nat0.Fast.Positive Nat.Fast.Unity) gs ks m List.Nil)
        (Nat0.Fast.Positive Nat.Fast.Unity)
  | List.Cons _ _ =>
      Map.Sorted.Annotated.map
        (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
        (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (fun (u : Tuple) . (u ++ results (Nat0.Fast.Positive Nat.Fast.Unity) gs ks m u)%list)
          (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
            (Tuple.project ks) m))
  end.

Module evaluation. (* Aggregation.evaluation *)

(* Coinciding relations give coinciding aggregates: what a tuple held with
 * a count of zero contributes is the identity of each monoid, so it is the
 * same as a tuple not held. This is what noninterference asks of the
 * meaning of [Aggregate].
 *)
(* Aggregation.evaluation.congruence *)
Theorem congruence
  : forall (ks : List Attribute) (gs : List Aggregator)
      (m1 : Database.Relation.T Nat0.Fast) (m2 : Database.Relation.T Nat0.Fast),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero m1 m2 ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (evaluate ks gs m1) (evaluate ks gs m2).
Proof.
  intros ks gs m1 m2 h.
  (* Every total is the same over the two relations. *)
  lemma totals
    : forall (A : Type) (op : A -> A -> A) (e : A) (M : Monoid op e) (c : Tuple -> A) (u : Tuple),
        total op e c &ks &m1 u = total op e c &ks &m2 u.
  { intros A op e M c u.
    simpl total in |- *.
    ipso
      (Map.Sorted.Annotated.accumulation.congruence Nat0.Fast.Zero (Tuple.project &ks)
        (fun (t : Tuple) (n : Nat0.Fast) . Power.nat0.fast &op &e n (&c t))
        &m1 &m2 (Map.Sorted.empty Tuple.compare)
        (fun (t : Tuple) . Identity.reflexivity &e) &h &u). }
  lemma values : forall (g : Aggregator) (u : Tuple), value g &ks &m1 u = value g &ks &m2 u.
  { intros g u.
    match &g with | | x | x | x | x | x end.
    - simpl value in |- *.
      leibniz
        (&totals _ Nat0.Fast.add Nat0.Fast.Zero _
          (fun (_ : Tuple) . Nat0.Fast.Positive Nat.Fast.Unity) &u)
        in |- *.
      quod idem est.
    - simpl value in |- *.
      leibniz
        (&totals _ Nat0.Fast.add Nat0.Fast.Zero _
          (fun (t : Tuple) .
            match Tuple.find &x t with
            | Some Value.Null => Nat0.Fast.Zero
            | Some _          => Nat0.Fast.Positive Nat.Fast.Unity
            | None            => Nat0.Fast.Zero
            end)
          &u)
        in |- *.
      quod idem est.
    - simpl value in |- *.
      leibniz
        (&totals _ (Option.adjoin Rational.Fast.add) None _
          (fun (t : Tuple) .
            match Tuple.find &x t with
            | Some (Value.Number r) => Some r
            | _                     => None
            end)
          &u)
        in |- *.
      quod idem est.
    - simpl value in |- *.
      leibniz
        (&totals _ (Option.adjoin (Product.direct Rational.Fast.add Nat.Fast.add)) None _
          (fun (t : Tuple) .
            match Tuple.find &x t with
            | Some (Value.Number r) => Some (r, Nat.Fast.Unity)%prod
            | _                     => None
            end)
          &u)
        in |- *.
      quod idem est.
    - simpl value in |- *.
      leibniz
        (&totals _ (Option.adjoin (Ordered.min Value.compare)) None _
          (fun (t : Tuple) .
            match Tuple.find &x t with
            | Some Value.Null => None
            | Some v          => Some v
            | None            => None
            end)
          &u)
        in |- *.
      quod idem est.
    - simpl value in |- *.
      leibniz
        (&totals _ (Option.adjoin (Ordered.max Value.compare)) None _
          (fun (t : Tuple) .
            match Tuple.find &x t with
            | Some Value.Null => None
            | Some v          => Some v
            | None            => None
            end)
          &u)
        in |- *.
      quod idem est. }
  lemma rows
    : forall (gs : List Aggregator) (i : Nat0.Fast) (u : Tuple),
        results i gs &ks &m1 u = results i gs &ks &m2 u.
  { intro gs'.
    match &gs' with | | g (gs'' by IH) end per List.induction.
    - intros i u.
      simpl in |- *.
      quod idem est.
    - intros i u.
      simpl in |- *.
      leibniz (&values &g &u), (&IH (Nat0.Fast.Positive (Nat0.Fast.successor &i)) &u) in |- *.
      quod idem est. }
  match &ks with | | a ks' end.
  - simpl evaluate in |- *.
    leibniz (&rows &gs (Nat0.Fast.Positive Nat.Fast.Unity) List.Nil) in |- *.
    ipso (Map.Sorted.Annotated.coincidence.reflexivity _ _).
  - simpl evaluate in |- *.
    (* A pushforward along two functions that agree everywhere, of two
     * coinciding relations, gives coinciding relations. *)
    lemma pushed
      : forall (h1 : Tuple -> Tuple) (h2 : Tuple -> Tuple)
          (n1 : Database.Relation.T Nat0.Fast) (n2 : Database.Relation.T Nat0.Fast),
          (forall (t : Tuple), h1 t = h2 t) ->
          Map.Sorted.Annotated.Coincident Nat0.Fast.Zero n1 n2 ->
          Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h1 n1)
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h2 n2).
    { intros h1 h2 n1 n2 hh hn.
      lemma e
        : forall (t : Tuple),
            &h1 t = &h2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t &n1 = Nat0.Fast.Zero.
      { intro t.
        ipso (disjoin (&hh &t), _). }
      ipso
        (Map.Sorted.Annotated.coincidence.transitivity Nat0.Fast.Zero _ _ _
          (@Map.Sorted.Annotated.pushing.forward.extensionality _ _ _ _ _ _ Tuple.compare _ _
            Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
            &h1 &h2 &n1 &e)
          (Map.Sorted.Annotated.pushing.forward.congruence _ _ _ &hn)). }
    let proof z
      := (modus aequans
           (@Support.indicator.specification _
             Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _ _
             Nat0.Fast.Zero),
           (Identity.reflexivity Nat0.Fast.Zero)).
    ipso
      (Map.Sorted.Annotated.mapping.congruence _ _ _ _ _ &z
        (&pushed _ _ _ _
          (fun (t : Tuple) .
            congru (fun (r : Tuple) . (t ++ r)%list),
              (&rows &gs (Nat0.Fast.Positive Nat.Fast.Unity) t))
          (Map.Sorted.Annotated.pushing.forward.congruence _ _ _ &h))).
Qed.

(* Aggregates of [MIN] and [MAX] alone see only which tuples a relation
 * holds, not how often: they give the same over the relation in which every
 * count is cut down to one. That relation is what [Distinct] computes, so
 * such a query gives the same over [Distinct e] as over [e], and needs no
 * key to count each tuple once.
 *)
(* Aggregation.evaluation.support *)
Theorem support
  : forall (ks : List Attribute) (gs : List Aggregator) (m : Database.Relation.T Nat0.Fast),
      (forall (g : Aggregator),
        (gs contains_member g)%container -> Aggregator.test.idempotent g = true) ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (evaluate ks gs m)
        (evaluate ks gs
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) m)).
Proof.
  let proof z
    := (modus aequans
         (@Support.indicator.specification _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _ _
           Nat0.Fast.Zero),
         (Identity.reflexivity Nat0.Fast.Zero)).
  (* In an idempotent monoid a tuple held [n] times, for [n] not zero,
   * contributes what it contributes once, so every total is the same over
   * the relation with its counts cut down to one. *)
  lemma totals
    : forall (A : Type) (op : A -> A -> A) (e : A) (M : Monoid op e) (I : Idempotent op)
        (c : Tuple -> A) (ks : List Attribute) (n : Database.Relation.T Nat0.Fast) (u : Tuple),
        total op e c ks n u
        = total op e c ks
            (Map.Sorted.Annotated.map
              (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) n)
            u.
  { intros A op e M I c ks n u.
    simpl total in |- *.
    leibniz
      (Map.Sorted.Annotated.accumulation.specification (plus := &op) (zero := &e)
        (Tuple.project &ks) (fun (t : Tuple) (k : Nat0.Fast) . Power.nat0.fast &op &e k (&c t))
        &n (Map.Sorted.empty Tuple.compare) &u),
      (Map.Sorted.Annotated.accumulation.specification (plus := &op) (zero := &e)
        (Tuple.project &ks) (fun (t : Tuple) (k : Nat0.Fast) . Power.nat0.fast &op &e k (&c t))
        (Map.Sorted.Annotated.map
          (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &n)
        (Map.Sorted.empty Tuple.compare) &u)
      in |- *.
    simpl Map.Sorted.Annotated.map in |- *.
    leibniz
      (Map.Sorted.mapping.conversion
        (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &n),
      (List.summation.mapping &op &e
        (fun (p : Product Tuple Nat0.Fast) .
          Support.iverson &e (Power.nat0.fast &op &e (Product.second p) (&c (Product.first p)))
            (Ordered.equal_to Tuple.compare (Tuple.project &ks (Product.first p)) &u))
        (Product.map.second
          (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)))
        (Map.Sorted.convert.into.list &n))
      in |- *.
    lemma summands
      : forall (p : Product Tuple Nat0.Fast),
          (Map.Sorted.convert.into.list &n contains_member p)%container ->
          Support.iverson &e (Power.nat0.fast &op &e (Product.second p) (&c (Product.first p)))
            (Ordered.equal_to Tuple.compare (Tuple.project &ks (Product.first p)) &u)
          = Support.iverson &e
              (Power.nat0.fast &op &e
                (Product.second
                  (Product.map.second
                    (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) p))
                (&c (Product.first
                  (Product.map.second
                    (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) p))))
              (Ordered.equal_to Tuple.compare
                (Tuple.project &ks
                  (Product.first
                    (Product.map.second
                      (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity))
                      p)))
                &u).
    { intros p _.
      match &p with | introduction t k end.
      simpl Product.map.second, Product.first, Product.second in |- *.
      leibniz (Power.nat0.fast.support (op := &op) (e := &e) (&c &t) &k) in |- *.
      quod idem est. }
    leibniz
      (List.summation.extensionality &op &e _ _ (Map.Sorted.convert.into.list &n) &summands)
      in |- *.
    ipso (Identity.reflexivity _). }
  (* [MIN] and [MAX] add up in [Ordered.min] and [Ordered.max] with an
   * identity adjoined, which are idempotent; the other aggregators are
   * ruled out by the test. *)
  lemma values
    : forall (g : Aggregator) (ks : List Attribute) (n : Database.Relation.T Nat0.Fast)
        (u : Tuple),
        Aggregator.test.idempotent g = true ->
        value g ks n u
        = value g ks
            (Map.Sorted.Annotated.map
              (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) n)
            u.
  { intros g ks n u h.
    match &g with | | x | x | x | x | x end.
    - simpl in &h.
      ex &h quodlibet.
    - simpl in &h.
      ex &h quodlibet.
    - simpl in &h.
      ex &h quodlibet.
    - simpl in &h.
      ex &h quodlibet.
    - simpl value in |- *.
      leibniz
        (&totals _ (Option.adjoin (Ordered.min Value.compare)) None _ _
          (fun (t : Tuple) .
            match Tuple.find &x t with
            | Some Value.Null => None
            | Some v          => Some v
            | None            => None
            end)
          &ks &n &u)
        in |- *.
      quod idem est.
    - simpl value in |- *.
      leibniz
        (&totals _ (Option.adjoin (Ordered.max Value.compare)) None _ _
          (fun (t : Tuple) .
            match Tuple.find &x t with
            | Some Value.Null => None
            | Some v          => Some v
            | None            => None
            end)
          &ks &n &u)
        in |- *.
      quod idem est. }
  lemma rows
    : forall (gs : List Aggregator) (ks : List Attribute) (n : Database.Relation.T Nat0.Fast)
        (i : Nat0.Fast) (u : Tuple),
        (forall (g : Aggregator),
          (gs contains_member g)%container -> Aggregator.test.idempotent g = true) ->
        results i gs ks n u
        = results i gs ks
            (Map.Sorted.Annotated.map
              (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) n)
            u.
  { intros gs ks n.
    match &gs with | | g (gs' by IH) end per List.induction.
    - intros i u _.
      simpl in |- *.
      quod idem est.
    - intros i u h.
      lemma hg : Aggregator.test.idempotent &g = true.
      { ipso (&h &g (disjoin (Identity.reflexivity &g), _)). }
      lemma ht
        : forall (g' : Aggregator),
            (&gs' contains_member g')%container -> Aggregator.test.idempotent g' = true.
      { intros g' k.
        ipso (&h &g' (disjoin _, &k)). }
      simpl in |- *.
      leibniz
        (&values &g &ks &n &u &hg), (&IH (Nat0.Fast.Positive (Nat0.Fast.successor &i)) &u &ht)
        in |- *.
      quod idem est. }
  (* A count and its indicator are both zero or both not. *)
  lemma indicators
    : forall (x : Nat0.Fast),
        Support.test Nat0.Fast.Zero x
        = Support.test Nat0.Fast.Zero
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) x).
  { intro x.
    match &x with | | p end.
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _). }
  (* Two relations that hold the same tuples, whatever the counts, have
   * the same indicators. *)
  lemma lifting
    : forall (n1 : Database.Relation.T Nat0.Fast) (n2 : Database.Relation.T Nat0.Fast),
        (forall (t : Tuple),
          Support.test Nat0.Fast.Zero (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t n1)
          = Support.test Nat0.Fast.Zero (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t n2)) ->
        Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) n1)
          (Map.Sorted.Annotated.map
            (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) n2).
  { intros n1 n2 hn.
    simpl Map.Sorted.Annotated.Coincident in |- *.
    intro k.
    leibniz
      (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
        (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &k &n1 &z),
      (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
        (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &k &n2 &z)
      in |- *.
    simpl Support.indicator in |- *.
    leibniz (&hn &k) in |- *.
    quod idem est. }
  lemma positivity : ~ (Nat0.Fast.Positive Nat.Fast.Unity = Nat0.Fast.Zero).
  { intro e.
    ex &e quodlibet. }
  (* A sum of counts is zero exactly when both counts are, since no count
   * is negative: whether it is zero is read from whether its terms are. *)
  lemma step
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        Support.test Nat0.Fast.Zero a = Support.test Nat0.Fast.Zero c ->
        Support.test Nat0.Fast.Zero b = Support.test Nat0.Fast.Zero d ->
        Support.test Nat0.Fast.Zero (Nat0.Fast.add a b)
        = Support.test Nat0.Fast.Zero (Nat0.Fast.add c d).
  { intros a b c d r1 r2.
    match
      (Support.testing.homomorphism (add := Nat0.Fast.add) (zero := Nat0.Fast.Zero)
        (mul := Nat0.Fast.mul) (one := Nat0.Fast.Positive Nat.Fast.Unity) &positivity)
    with | ha _ end.
    match &ha with | ad _ end.
    leibniz (&ad &a &b), (&ad &c &d), &r1, &r2 in |- *.
    quod idem est. }
  (* Pushed forward along functions that agree everywhere, two relations
   * that hold the same tuples give two that hold the same tuples. *)
  lemma supports
    : forall (h1 : Tuple -> Tuple) (h2 : Tuple -> Tuple)
        (n1 : Database.Relation.T Nat0.Fast) (n2 : Database.Relation.T Nat0.Fast),
        (forall (t : Tuple), h1 t = h2 t) ->
        (forall (t : Tuple),
          Support.test Nat0.Fast.Zero (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t n1)
          = Support.test Nat0.Fast.Zero (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t n2)) ->
        forall (u : Tuple),
          Support.test Nat0.Fast.Zero
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
              (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h1 n1))
          = Support.test Nat0.Fast.Zero
              (Map.Sorted.Annotated.annotation Nat0.Fast.Zero u
                (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                  h2 n2)).
  { intros h1 h2 n1 n2 hh hn u.
    lemma middle
      : Support.test Nat0.Fast.Zero
          (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &u
            (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare &h1 &n1))
        = Support.test Nat0.Fast.Zero
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero &u
              (Map.Sorted.Annotated.push.forward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
                &h1 &n2)).
    { ipso
        (Map.Sorted.Annotated.pushing.forward.monotonicity
          (plus := Nat0.Fast.add) (zero := Nat0.Fast.Zero) (times := Nat0.Fast.mul)
          (one := Nat0.Fast.Positive Nat.Fast.Unity)
          (fun (a : Nat0.Fast) (c : Nat0.Fast) .
            Support.test Nat0.Fast.Zero a = Support.test Nat0.Fast.Zero c)
          &h1 &n1 &n2 &u (Identity.reflexivity _) &step &hn). }
    lemma e
      : forall (t : Tuple),
          &h1 t = &h2 t \/ Map.Sorted.Annotated.annotation Nat0.Fast.Zero t &n2 = Nat0.Fast.Zero.
    { intro t.
      ipso (disjoin (&hh &t), _). }
    let proof extension
      := (@Map.Sorted.Annotated.pushing.forward.extensionality _ _ _ _ _ _ Tuple.compare _ _
           Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
           &h1 &h2 &n2 &e).
    leibniz &middle, (&extension &u) in |- *.
    quod idem est. }
  intros ks gs m h.
  (* [m] and its indicator hold the same tuples. *)
  lemma base
    : forall (t : Tuple),
        Support.test Nat0.Fast.Zero (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t &m)
        = Support.test Nat0.Fast.Zero
            (Map.Sorted.Annotated.annotation Nat0.Fast.Zero t
              (Map.Sorted.Annotated.map
                (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &m)).
  { intro t.
    leibniz
      (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
        (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &t &m &z)
      in |- *.
    ipso (&indicators _). }
  match &ks with | | a ks' end.
  - simpl evaluate in |- *.
    leibniz (&rows &gs List.Nil &m (Nat0.Fast.Positive Nat.Fast.Unity) List.Nil &h) in |- *.
    ipso (Map.Sorted.Annotated.coincidence.reflexivity _ _).
  - (* Grouping projects and then appends the values of the aggregators; both
     * steps keep which tuples are held, and the indicator then forgets the
     * counts. *)
    simpl evaluate in |- *.
    ipso
      (&lifting _ _
        (&supports _ _ _ _
          (fun (t : Tuple) .
            congru (fun (r : Tuple) . (t ++ r)%list),
              (&rows &gs (List.Cons &a &ks') &m (Nat0.Fast.Positive Nat.Fast.Unity) t &h))
          (&supports (Tuple.project (List.Cons &a &ks')) (Tuple.project (List.Cons &a &ks'))
            &m
            (Map.Sorted.Annotated.map
              (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)) &m)
            (fun (t : Tuple) . Identity.reflexivity _) &base))).
Qed.

End evaluation. (* Aggregation.evaluation *)

End Aggregation. (* Aggregation *)

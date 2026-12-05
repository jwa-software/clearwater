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
 * every row counts the tuples. [SUM], [AVG], [MIN] and [MAX] pass over
 * [Null], and give [Null] where nothing is left: each adds up in a monoid
 * with an identity adjoined, [None], which stands for that. [AVG] adds up
 * a sum and a count together; the count of a value that is there is
 * positive, so the quotient needs no case for zero.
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
        (Map.Sorted.Annotated.pushforward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
          (fun (u : Tuple) . (u ++ results (Nat0.Fast.Positive Nat.Fast.Unity) gs ks m u)%list)
          (Map.Sorted.Annotated.pushforward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare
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
    match &g with | | x | x | x | x end.
    - simpl value in |- *.
      leibniz
        (&totals _ Nat0.Fast.add Nat0.Fast.Zero _
          (fun (_ : Tuple) . Nat0.Fast.Positive Nat.Fast.Unity) &u)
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
            (Map.Sorted.Annotated.pushforward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h1 n1)
            (Map.Sorted.Annotated.pushforward Nat0.Fast.add Nat0.Fast.Zero Tuple.compare h2 n2).
    { intros h1 h2 n1 n2 hh hn.
      (* Scaling respects coincidence in its function as well as in its
       * map. *)
      lemma scaled
        : forall (f : Tuple -> Nat0.Fast) (g : Tuple -> Nat0.Fast)
            (n : Database.Relation.T Nat0.Fast) (n' : Database.Relation.T Nat0.Fast),
            (forall (t : Tuple), f t = g t) ->
            Map.Sorted.Annotated.Coincident Nat0.Fast.Zero n n' ->
            Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
              (Map.Sorted.Annotated.scale Nat0.Fast.mul f n)
              (Map.Sorted.Annotated.scale Nat0.Fast.mul g n').
      { intros f g n n' hfg hn'.
        simpl Map.Sorted.Annotated.Coincident in |- *.
        intro k.
        leibniz
          (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
            Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
            &f &k &n),
          (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
            Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
            &g &k &n')
          in |- *.
        leibniz (&hfg &k), (&hn' &k) in |- *.
        quod idem est. }
      simpl Map.Sorted.Annotated.Coincident in |- *.
      intro u.
      leibniz
        (@Map.Sorted.Annotated.pushforward.specification _ _ _ _ Tuple.compare _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          &h1 &n1 &u),
        (@Map.Sorted.Annotated.pushforward.specification _ _ _ _ Tuple.compare _ _
          Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) _
          &h2 &n2 &u)
        in |- *.
      ipso
        (Map.Sorted.Annotated.sum.congruence _ _
          (&scaled _ _ _ _
            (fun (t : Tuple) .
              congru
                (fun (y : Tuple) .
                  Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
                    (Ordered.equal_to Tuple.compare y &u)),
                (&hh t))
            &hn)). }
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
          (Map.Sorted.Annotated.pushforward.congruence _ _ _ &h))).
Qed.

End evaluation. (* Aggregation.evaluation *)

End Aggregation. (* Aggregation *)

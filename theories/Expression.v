(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.
From Clearwater Require Import Database.

Local Unset Elimination Schemes.

Module Aggregator. (* Aggregator *)

(* What an aggregate of SQL computes over the rows of a group: [Count] is
 * [COUNT] with a star, the number of rows; [CountOf] is [COUNT] of an
 * attribute, the number of rows in which it is not [NULL]; [Sum],
 * [Average], [Minimum] and [Maximum] are [SUM], [AVG], [MIN] and [MAX] of an
 * attribute. (The star is not written here: in a comment of Rocq it would
 * open a nested comment.)
 *)
(* Aggregator.T *)
Inductive T : Type :=
  | Count   : T
  | CountOf : Attribute -> T
  | Sum     : Attribute -> T
  | Average : Attribute -> T
  | Minimum : Attribute -> T
  | Maximum : Attribute -> T.

Abbreviation Aggregator := T.

Module test. (* Aggregator.test *)

(* Whether an aggregator adds up in an idempotent monoid, where adding a
 * value to itself gives the value again: [MIN] and [MAX]. Such an
 * aggregator gives the same over a relation whatever the counts of its
 * tuples, so long as no count becomes zero.
 * [g] is the aggregator. Returns [true] for [Minimum] and [Maximum].
 *)
(* Aggregator.test.idempotent *)
(* [Aggregator -> Bool] *)
Definition idempotent := fun (g : T) .
  match g with
  | Count     => false
  | CountOf _ => false
  | Sum _     => false
  | Average _ => false
  | Minimum _ => true
  | Maximum _ => true
  end.

End test. (* Aggregator.test *)

End Aggregator. (* Aggregator *)

Abbreviation Aggregator := Aggregator.T.

Module Expression. (* Expression *)

(* The core language that a query of SQL is elaborated into: an expression
 * of the algebra of relations. [Scan r a] reads the relation named [r] under
 * the table alias [a], as [FROM r a] does; [Filter p e] keeps the tuples of
 * [e] for which [p] is true; [Join a b e1 e2] pairs a tuple of [e1] with a
 * tuple of [e2] where the attribute [a] of the first equals the attribute
 * [b] of the second;
 * [Aggregate ks gs e] groups the tuples of [e] by the attributes [ks] and
 * computes the aggregators [gs] over each group; [Project b e] keeps the
 * attributes [b] of each tuple of [e]; [Distinct e] keeps each tuple of [e]
 * once; [SemiJoin a b e1 e2] keeps the tuples of [e1] that have a partner
 * in [e2], as [EXISTS] does; [LeftJoin a b e1 e2] is [Join a b e1 e2] with
 * every tuple of [e1] that has no partner kept as well. A query is an
 * [Aggregate]. What the operators compute is given by [evaluate].
 *)
(* Expression.T *)
Inductive T : Type :=
  | Scan      : Ascii.String -> Ascii.String -> T
  | Filter    : Predicate -> T -> T
  | Join      : Attribute -> Attribute -> T -> T -> T
  | Aggregate : List Attribute -> List Aggregator -> T -> T
  | Project   : List Attribute -> T -> T
  | Distinct  : T -> T
  | SemiJoin  : Attribute -> Attribute -> T -> T -> T
  | LeftJoin  : Attribute -> Attribute -> T -> T -> T.

Abbreviation Expression := T.

(* The eliminator that [match ... per] takes, written out. [Filter],
 * [Aggregate], [Project] and [Distinct] have one expression and the three
 * joins two, so their steps take a hypothesis for each, stated right after
 * the expression it is about.
 *)
(* Expression.induction *)
Definition induction
  : forall (P : Expression -> Prop),
      (forall (r : Ascii.String) (a : Ascii.String), P (Scan r a)) ->
      (forall (p : Predicate) (e : Expression), P e -> P (Filter p e)) ->
      (forall (a : Attribute) (b : Attribute) (e1 : Expression), P e1 ->
        forall (e2 : Expression), P e2 -> P (Join a b e1 e2)) ->
      (forall (ks : List Attribute) (gs : List Aggregator) (e : Expression), P e ->
        P (Aggregate ks gs e)) ->
      (forall (b : List Attribute) (e : Expression), P e -> P (Project b e)) ->
      (forall (e : Expression), P e -> P (Distinct e)) ->
      (forall (a : Attribute) (b : Attribute) (e1 : Expression), P e1 ->
        forall (e2 : Expression), P e2 -> P (SemiJoin a b e1 e2)) ->
      (forall (a : Attribute) (b : Attribute) (e1 : Expression), P e1 ->
        forall (e2 : Expression), P e2 -> P (LeftJoin a b e1 e2)) ->
      (forall (e : Expression), P e)
  := fun (P : Expression -> Prop)
      (scan : forall (r : Ascii.String) (a : Ascii.String), P (Scan r a))
      (filter : forall (p : Predicate) (e : Expression), P e -> P (Filter p e))
      (join : forall (a : Attribute) (b : Attribute) (e1 : Expression), P e1 ->
                forall (e2 : Expression), P e2 -> P (Join a b e1 e2))
      (aggregate : forall (ks : List Attribute) (gs : List Aggregator) (e : Expression),
                     P e -> P (Aggregate ks gs e))
      (project : forall (b : List Attribute) (e : Expression), P e -> P (Project b e))
      (distinct : forall (e : Expression), P e -> P (Distinct e))
      (semijoin : forall (a : Attribute) (b : Attribute) (e1 : Expression), P e1 ->
                    forall (e2 : Expression), P e2 -> P (SemiJoin a b e1 e2))
      (left_join : forall (a : Attribute) (b : Attribute) (e1 : Expression), P e1 ->
                     forall (e2 : Expression), P e2 -> P (LeftJoin a b e1 e2)) .
      fix go (e : Expression) : P e :=
        match e with
        | Scan r a            => scan r a
        | Filter p e'         => filter p e' (go e')
        | Join a b e1 e2      => join a b e1 (go e1) e2 (go e2)
        | Aggregate ks gs e'  => aggregate ks gs e' (go e')
        | Project b e'        => project b e' (go e')
        | Distinct e'         => distinct e' (go e')
        | SemiJoin a b e1 e2  => semijoin a b e1 (go e1) e2 (go e2)
        | LeftJoin a b e1 e2  => left_join a b e1 (go e1) e2 (go e2)
        end.

(* The number of operators of an expression, each counted once: one for
 * the operator at the top and the operators of what it is over.
 * [e] is the expression. Returns the number.
 *)
(* Expression.size *)
(* [Expression -> Nat0.Fast] *)
Fixpoint size (e : Expression) {struct e} : Nat0.Fast :=
  match e with
  | Scan _ _          => Nat0.Fast.Positive Nat.Fast.Unity
  | Filter _ e'       => Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (size e')
  | Join _ _ e1 e2    =>
      Nat0.Fast.add (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (size e1)) (size e2)
  | Aggregate _ _ e'  => Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (size e')
  | Project _ e'      => Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (size e')
  | Distinct e'       => Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (size e')
  | SemiJoin _ _ e1 e2 =>
      Nat0.Fast.add (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (size e1)) (size e2)
  | LeftJoin _ _ e1 e2 =>
      Nat0.Fast.add (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (size e1)) (size e2)
  end.

(* What an expression computes on a database: a relation annotated in the
 * semiring of the database, in the natural numbers how often each tuple of
 * the result occurs. A scan reads the relation and sets the alias of the
 * query on every tuple; a filter multiplies each annotation by the
 * indicator of its predicate; a join multiplies the annotations of every
 * two tuples, at the two tuples put together, and keeps the pairs that
 * agree on the two attributes. That condition is the comparison [a = b] of
 * SQL, which is false or unknown where either side is [Null], so its
 * indicator is used. A projection adds up the annotations of the tuples
 * that agree on the attributes kept; [Distinct] sends every annotation
 * that is not [zero] to [one], which needs [zero] to be recognised, hence
 * [Comparable K]; the semijoin and the left join are those of
 * [Database.Relation]. An aggregate is not an operation of a semiring and
 * needs the counts of the natural numbers, so its meaning is a parameter
 * here, supplied where the annotations are counts.
 * [plus], [zero], [times] and [one] are those of the semiring, [aggregate]
 * gives the result of grouping by attributes and computing aggregators
 * over a relation, [d] is the database and [e] the expression. Returns the
 * relation that [e] computes on [d].
 *)
(* Expression.evaluate *)
(* [forall {K : Type}, Comparable K -> (K -> K -> K) -> K -> (K -> K -> K) -> K ->
 *   (List Attribute -> List Aggregator -> Database.Relation.T K -> Database.Relation.T K) ->
 *   Database K -> Expression -> Database.Relation.T K]
 *)
Fixpoint evaluate {K : Type} {C : Comparable K}
  (plus : K -> K -> K) (zero : K) (times : K -> K -> K) (one : K)
  (aggregate : List Attribute -> List Aggregator -> Database.Relation.T K -> Database.Relation.T K)
  (d : Database K) (e : Expression) {struct e} : Database.Relation.T K :=
  match e with
  | Scan r a           =>
      Map.Sorted.Annotated.push.forward plus zero Tuple.compare (Tuple.set_alias a) (d r)
  | Filter p e'        =>
      Map.Sorted.Annotated.scale times (Predicate.indicator zero one p)
        (evaluate plus zero times one aggregate d e')
  | Join a b e1 e2     =>
      Map.Sorted.Annotated.scale times
        (Predicate.indicator zero one
          (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b)))
        (Map.Sorted.Annotated.convolve plus zero times Tuple.compare
          (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list)
          (evaluate plus zero times one aggregate d e1)
          (evaluate plus zero times one aggregate d e2))
  | Aggregate ks gs e' => aggregate ks gs (evaluate plus zero times one aggregate d e')
  | Project b e'       =>
      Map.Sorted.Annotated.push.forward plus zero Tuple.compare (Tuple.project b)
        (evaluate plus zero times one aggregate d e')
  | Distinct e'        =>
      Map.Sorted.Annotated.map (Support.indicator zero one)
        (evaluate plus zero times one aggregate d e')
  | SemiJoin a b e1 e2 =>
      Database.Relation.semijoin plus zero times one a b
        (evaluate plus zero times one aggregate d e1)
        (evaluate plus zero times one aggregate d e2)
  | LeftJoin a b e1 e2 =>
      Database.Relation.left_join plus zero times one a b
        (evaluate plus zero times one aggregate d e1)
        (evaluate plus zero times one aggregate d e2)
  end.

Module evaluation. (* Expression.evaluation *)

(* Databases that annotate every tuple alike give results that annotate
 * every tuple alike: every operator respects coincidence, an aggregate as
 * long as its meaning does. No guard is needed.
 *)
(* Expression.evaluation.congruence *)
Theorem congruence
  : forall {K : Type} {C : Comparable K}
      {plus : K -> K -> K} {zero : K} {times : K -> K -> K} {one : K}
      {S : Semi.Ring plus zero times one}
      (aggregate
        : List Attribute -> List Aggregator -> Database.Relation.T K -> Database.Relation.T K)
      (d1 : Database K) (d2 : Database K) (e : Expression),
      (forall (ks : List Attribute) (gs : List Aggregator) (m1 : Database.Relation.T K)
         (m2 : Database.Relation.T K),
         Map.Sorted.Annotated.Coincident zero m1 m2 ->
         Map.Sorted.Annotated.Coincident zero (aggregate ks gs m1) (aggregate ks gs m2)) ->
      Database.Coincident zero d1 d2 ->
      Map.Sorted.Annotated.Coincident zero
        (evaluate plus zero times one aggregate d1 e)
        (evaluate plus zero times one aggregate d2 e).
Proof.
  intros K C plus zero times one S aggregate d1 d2 e hagg hd.
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project b (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - ipso (Map.Sorted.Annotated.pushing.forward.congruence _ _ _ (&hd &r)).
  - ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ &IH).
  - ipso
      (Map.Sorted.Annotated.scaling.congruence _ _ _
        (Map.Sorted.Annotated.convolution.congruence _ _ _ _ _ &IH1 &IH2)).
  - ipso (&hagg &ks &gs _ _ &IH).
  - ipso (Map.Sorted.Annotated.pushing.forward.congruence _ _ _ &IH).
  - (* [Distinct] keeps an annotation of [zero] as [zero], which is what a
     * map of annotations needs to respect coincidence. *)
    let proof z
      := (modus aequans
           (@Support.indicator.specification _ &plus &zero &times &one &S &C &zero),
           (Identity.reflexivity &zero)).
    ipso (Map.Sorted.Annotated.mapping.congruence _ _ _ _ _ &z &IH).
  - ipso (Database.Relation.semijoin.congruence &a &b _ _ _ _ &IH1 &IH2).
  - ipso (Database.Relation.left_join.congruence &a &b _ _ _ _ &IH1 &IH2).
Qed.

End evaluation. (* Expression.evaluation *)

End Expression. (* Expression *)

Abbreviation Expression := Expression.T.

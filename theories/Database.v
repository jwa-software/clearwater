(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.
From Clearwater Require Import Signature.

Local Unset Elimination Schemes.

Module Database. (* Database *)

Module Relation. (* Database.Relation *)

(* A relation annotated in a semiring [K]: each tuple carries an element of
 * [K], and a tuple that the map does not hold carries [zero]. In the
 * natural numbers the annotation is how often the tuple is there, so the
 * relation is a bag. The tuples of a relation stored under the name [r]
 * name their attributes with the alias [r], as a predicate of validity is
 * written; a scan sets the alias that a query gives the relation.
 * [K] is the type of the annotations.
 *)
(* Database.Relation.T *)
(* [Type -> Type] *)
Definition T := fun (K : Type) . Map.Sorted Tuple.compare K.

Abbreviation Relation := T.

(* The tuples of [m1] that have a partner in [m2], as [EXISTS] keeps a row:
 * each tuple [t1] keeps its annotation where some tuple [t2] of [m2] has
 * [a] of [t1] equal to [b] of [t2], as SQL compares them, and gets [zero]
 * where none has. How many partners [t1] has does not matter.
 * [plus], [zero], [times] and [one] are those of the semiring, [a] and [b]
 * the attributes compared, [m1] the relation kept from and [m2] the one
 * searched. Returns the tuples of [m1] that have a partner.
 *)
(* Database.Relation.semijoin *)
(* [forall {K : Type}, Comparable K -> (K -> K -> K) -> K -> (K -> K -> K) -> K ->
 *   Attribute -> Attribute -> T K -> T K -> T K]
 *)
Definition semijoin
  := fun {K : Type} {C : Comparable K} (plus : K -> K -> K) (zero : K) (times : K -> K -> K)
      (one : K) (a : Attribute) (b : Attribute) (m1 : T K) (m2 : T K) .
  Map.Sorted.Annotated.scale times
    (fun (t1 : Tuple) .
      Support.indicator zero one
        (Map.Sorted.Annotated.sum plus zero
          (Map.Sorted.Annotated.scale times
            (fun (t2 : Tuple) .
              Predicate.indicator zero one
                (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b))
                (t1 ++ t2)%list)
            m2)))
    m1.

(* The left join of [m1] and [m2]: the join of the two on [a] equal to
 * [b], and besides it each tuple of [m1] that has no partner in [m2], with
 * its annotation. Such a tuple is kept as it is, without the attributes of
 * [m2]: an attribute that a tuple does not give is read as [Null], which
 * is what SQL puts there.
 * [plus], [zero], [times] and [one] are those of the semiring, [a] and [b]
 * the attributes compared, [m1] the relation every tuple of which is kept
 * and [m2] the other. Returns the left join.
 *)
(* Database.Relation.left_join *)
(* [forall {K : Type}, Comparable K -> (K -> K -> K) -> K -> (K -> K -> K) -> K ->
 *   Attribute -> Attribute -> T K -> T K -> T K]
 *)
Definition left_join
  := fun {K : Type} {C : Comparable K} (plus : K -> K -> K) (zero : K) (times : K -> K -> K)
      (one : K) (a : Attribute) (b : Attribute) (m1 : T K) (m2 : T K) .
  Map.Sorted.Annotated.add plus zero
    (Map.Sorted.Annotated.scale times
      (Predicate.indicator zero one
        (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b)))
      (Map.Sorted.Annotated.convolve plus zero times Tuple.compare
        (fun (t1 : Tuple) (t2 : Tuple) . (t1 ++ t2)%list) m1 m2))
    (Map.Sorted.Annotated.scale times
      (fun (t1 : Tuple) .
        Support.complement.indicator zero one
          (Map.Sorted.Annotated.sum plus zero
            (Map.Sorted.Annotated.scale times
              (fun (t2 : Tuple) .
                Predicate.indicator zero one
                  (Predicate.Comparison Comparator.EqualTo (Operand.Attribute a) (Operand.Attribute b))
                  (t1 ++ t2)%list)
              m2)))
      m1).

(* The attributes [b] are a key of [m]: projected onto [b], [m] is a set,
 * which [Distinct] leaves as it is. In the natural numbers no two tuples
 * of [m] agree on [b], and none is held twice. The projection takes the
 * attributes in the order of the set.
 * [plus], [zero] and [one] are those of the semiring, [b] the attributes
 * and [m] the relation. Holds when the projection of [m] onto [b]
 * coincides with its [Distinct].
 *)
(* Database.Relation.Key *)
(* [forall {K : Type}, Comparable K -> (K -> K -> K) -> K -> K ->
 *   Menge.Sorted Attribute.compare -> T K -> Prop]
 *)
Definition Key
  := fun {K : Type} {C : Comparable K} (plus : K -> K -> K) (zero : K) (one : K)
      (b : Menge.Sorted Attribute.compare) (m : T K) .
  Map.Sorted.Annotated.Coincident zero
    (Map.Sorted.Annotated.push.forward plus zero Tuple.compare
      (Tuple.project (Menge.Sorted.convert.into.list b)) m)
    (Map.Sorted.Annotated.map (Support.indicator zero one)
      (Map.Sorted.Annotated.push.forward plus zero Tuple.compare
        (Tuple.project (Menge.Sorted.convert.into.list b)) m)).

Module semijoin. (* Database.Relation.semijoin *)

(* Coinciding relations give coinciding semijoins. *)
(* Database.Relation.semijoin.congruence *)
Theorem congruence
  : forall {K : Type} {C : Comparable K}
      {plus : K -> K -> K} {zero : K} {times : K -> K -> K} {one : K}
      {S : Semi.Ring plus zero times one}
      (a : Attribute) (b : Attribute) (m1 : T K) (m1' : T K) (m2 : T K) (m2' : T K),
      Map.Sorted.Annotated.Coincident zero m1 m1' ->
      Map.Sorted.Annotated.Coincident zero m2 m2' ->
      Map.Sorted.Annotated.Coincident zero
        (semijoin plus zero times one a b m1 m2) (semijoin plus zero times one a b m1' m2').
Proof.
  intros K C plus zero times one S a b m1 m1' m2 m2' h1 h2.
  (* Scaling respects coincidence in its function as well as in its map. *)
  lemma scaled
    : forall (f : Tuple -> K) (g : Tuple -> K) (n : T K) (n' : T K),
        (forall (t : Tuple), f t = g t) ->
        Map.Sorted.Annotated.Coincident &zero n n' ->
        Map.Sorted.Annotated.Coincident &zero
          (Map.Sorted.Annotated.scale &times f n) (Map.Sorted.Annotated.scale &times g n').
  { intros f g n n' hfg hn.
    lemma e
      : forall (t : Tuple), &f t = &g t \/ Map.Sorted.Annotated.annotation &zero t &n = &zero.
    { intro t.
      ipso (disjoin (&hfg &t), _). }
    ipso
      (Map.Sorted.Annotated.coincidence.transitivity &zero _ _ _
        (@Map.Sorted.Annotated.scaling.extensionality _ _ _ _ _ &plus &zero &times &one &S
          &f &g &n &e)
        (@Map.Sorted.Annotated.scaling.congruence _ _ _ _ _ &plus &zero &times &one &S
          &g &n &n' &hn)). }
  lemma partners
    : forall (t1 : Tuple),
        Support.indicator &zero &one
          (Map.Sorted.Annotated.sum &plus &zero
            (Map.Sorted.Annotated.scale &times
              (fun (t2 : Tuple) .
                Predicate.indicator &zero &one
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (t1 ++ t2)%list)
              &m2))
        = Support.indicator &zero &one
            (Map.Sorted.Annotated.sum &plus &zero
              (Map.Sorted.Annotated.scale &times
                (fun (t2 : Tuple) .
                  Predicate.indicator &zero &one
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (t1 ++ t2)%list)
                &m2')).
  { intro t1.
    ipso
      (congru (Support.indicator &zero &one),
        (Map.Sorted.Annotated.sum.congruence _ _
          (Map.Sorted.Annotated.scaling.congruence _ _ _ &h2))). }
  ipso (&scaled _ _ _ _ &partners &h1).
Qed.

End semijoin. (* Database.Relation.semijoin *)

Module left_join. (* Database.Relation.left_join *)

(* Coinciding relations give coinciding left joins. *)
(* Database.Relation.left_join.congruence *)
Theorem congruence
  : forall {K : Type} {C : Comparable K}
      {plus : K -> K -> K} {zero : K} {times : K -> K -> K} {one : K}
      {S : Semi.Ring plus zero times one}
      (a : Attribute) (b : Attribute) (m1 : T K) (m1' : T K) (m2 : T K) (m2' : T K),
      Map.Sorted.Annotated.Coincident zero m1 m1' ->
      Map.Sorted.Annotated.Coincident zero m2 m2' ->
      Map.Sorted.Annotated.Coincident zero
        (left_join plus zero times one a b m1 m2) (left_join plus zero times one a b m1' m2').
Proof.
  intros K C plus zero times one S a b m1 m1' m2 m2' h1 h2.
  (* Scaling respects coincidence in its function as well as in its map. *)
  lemma scaled
    : forall (f : Tuple -> K) (g : Tuple -> K) (n : T K) (n' : T K),
        (forall (t : Tuple), f t = g t) ->
        Map.Sorted.Annotated.Coincident &zero n n' ->
        Map.Sorted.Annotated.Coincident &zero
          (Map.Sorted.Annotated.scale &times f n) (Map.Sorted.Annotated.scale &times g n').
  { intros f g n n' hfg hn.
    lemma e
      : forall (t : Tuple), &f t = &g t \/ Map.Sorted.Annotated.annotation &zero t &n = &zero.
    { intro t.
      ipso (disjoin (&hfg &t), _). }
    ipso
      (Map.Sorted.Annotated.coincidence.transitivity &zero _ _ _
        (@Map.Sorted.Annotated.scaling.extensionality _ _ _ _ _ &plus &zero &times &one &S
          &f &g &n &e)
        (@Map.Sorted.Annotated.scaling.congruence _ _ _ _ _ &plus &zero &times &one &S
          &g &n &n' &hn)). }
  lemma partners
    : forall (t1 : Tuple),
        Support.complement.indicator &zero &one
          (Map.Sorted.Annotated.sum &plus &zero
            (Map.Sorted.Annotated.scale &times
              (fun (t2 : Tuple) .
                Predicate.indicator &zero &one
                  (Predicate.Comparison Comparator.EqualTo
                    (Operand.Attribute &a) (Operand.Attribute &b))
                  (t1 ++ t2)%list)
              &m2))
        = Support.complement.indicator &zero &one
            (Map.Sorted.Annotated.sum &plus &zero
              (Map.Sorted.Annotated.scale &times
                (fun (t2 : Tuple) .
                  Predicate.indicator &zero &one
                    (Predicate.Comparison Comparator.EqualTo
                      (Operand.Attribute &a) (Operand.Attribute &b))
                    (t1 ++ t2)%list)
                &m2')).
  { intro t1.
    ipso
      (congru (Support.complement.indicator &zero &one),
        (Map.Sorted.Annotated.sum.congruence _ _
          (Map.Sorted.Annotated.scaling.congruence _ _ _ &h2))). }
  ipso
    (Map.Sorted.Annotated.addition.congruence _ _ _ _
      (Map.Sorted.Annotated.scaling.congruence _ _ _
        (Map.Sorted.Annotated.convolution.congruence _ _ _ _ _ &h1 &h2))
      (&scaled _ _ _ _ &partners &h1)).
Qed.

End left_join. (* Database.Relation.left_join *)

End Relation. (* Database.Relation *)

(* A database annotated in a semiring [K]: a relation for every name. A
 * function rather than a map, so that a name that holds no data reads as
 * the relation that holds no tuple, without a case of its own.
 * [K] is the type of the annotations.
 *)
(* Database.T *)
(* [Type -> Type] *)
Definition T := fun (K : Type) . Ascii.String -> Relation.T K.

Abbreviation Database := T.

(* The valid part of a database: each tuple of a relation whose signature
 * gives a predicate of validity, multiplied by the indicator of that
 * predicate, so that an invalid tuple carries [zero] and a valid one keeps
 * its annotation. A relation with no predicate of validity, or none in the
 * signature, is kept whole.
 * [zero], [times] and [one] are those of the semiring, [s] is the
 * signature and [d] the database. Returns the valid part of [d].
 *)
(* Database.valid_part *)
(* [forall {K : Type}, K -> (K -> K -> K) -> K -> Signature -> Database K -> Database K] *)
Definition valid_part
  := fun {K : Type} (zero : K) (times : K -> K -> K) (one : K) (s : Signature)
      (d : Database K) .
  fun (r : Ascii.String) .
    match Signature.find r s with
    | Some rel =>
        match Signature.Relation.validity rel with
        | Some v => Map.Sorted.Annotated.scale times (Predicate.indicator zero one v) (d r)
        | None   => d r
        end
    | None     => d r
    end.

(* Two databases that annotate every tuple of every relation alike. Equality
 * of the maps would compare the shapes of their trees, and a tuple held
 * with [zero] is the same as a tuple not held, so this is the equality of
 * databases.
 * [zero] is that of the semiring, [d1] the first database and [d2] the
 * second.
 *)
(* Database.Coincident *)
(* [forall {K : Type}, K -> Database K -> Database K -> Prop] *)
Definition Coincident := fun {K : Type} (zero : K) (d1 : Database K) (d2 : Database K) .
  forall (r : Ascii.String), Map.Sorted.Annotated.Coincident zero (d1 r) (d2 r).

(* Every tuple that a database holds under the name [r] names its
 * attributes with the alias [r], as a record of a table does with the name
 * of its table. A tuple that is not there, annotated with [zero], may be
 * anything. Said as a disjunction, so that a proof can take the two cases
 * without deciding whether an annotation is [zero].
 * [zero] is that of the semiring and [d] the database. Holds when each
 * tuple of each relation of [d] is under the name of the relation or is
 * annotated with [zero].
 *)
(* Database.Aliased *)
(* [forall {K : Type}, K -> Database K -> Prop] *)
Definition Aliased := fun {K : Type} (zero : K) (d : Database K) .
  forall (r : Ascii.String) (t : Tuple),
    Tuple.Aliased r t \/ Map.Sorted.Annotated.annotation zero t (d r) = zero.

(* A database fits a signature: every relation that the signature gives a
 * key has that column as a key, named with the name of the relation as
 * its alias, as the tuples of the relation are. In the natural numbers no
 * two records of such a relation share their key, and none is there
 * twice.
 * [plus], [zero] and [one] are those of the semiring, [s] the signature and
 * [d] the database. Holds when each relation of [d] that has a key in [s]
 * has it as a [Relation.Key].
 *)
(* Database.Fits *)
(* [forall {K : Type}, Comparable K -> (K -> K -> K) -> K -> K ->
 *   Signature -> Database K -> Prop]
 *)
Definition Fits
  := fun {K : Type} {C : Comparable K} (plus : K -> K -> K) (zero : K) (one : K) (s : Signature)
      (d : Database K) .
  forall (r : Ascii.String) (rel : Signature.Relation.T) (k : Ascii.String),
    Signature.find r s = Some rel ->
    Signature.Relation.key rel = Some k ->
    Relation.Key plus zero one
      (Menge.Sorted.insert (Product.introduction r k) (Menge.Sorted.empty Attribute.compare))
      (d r).

End Database. (* Database *)

Abbreviation Database := Database.T.

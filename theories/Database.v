(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.All.
From JW Require Import Coding.Text.All.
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

End Database. (* Database *)

Abbreviation Database := Database.T.

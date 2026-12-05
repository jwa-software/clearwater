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
From Clearwater Require Import Noninterference.
From Clearwater Require Import Admissibility.

Local Unset Elimination Schemes.

(* The check on one example, settled by computation: a count of the
 * patients with type 2 diabetes, once as a model might draft it, which the
 * check rejects, and once written with EXISTS, which it admits. Nothing
 * else depends on this file, and the program does not carry it.
 *)
Module Illustration. (* Illustration *)

(* Patients, their conditions, and the codes of each condition. A condition
 * whose verification status is refuted does not count. A condition can
 * carry several codes, so the codes have no key.
 *)
(* Illustration.signature *)
(* [Signature] *)
Definition signature : Signature :=
  Map.Sorted.convert.from.list Ascii.String.compare
    (List.Cons
      (Product.introduction "patient"%a
        (Signature.Relation.introduction (List.Cons "id"%a List.Nil) (Some "id"%a) None))
    (List.Cons
      (Product.introduction "condition"%a
        (Signature.Relation.introduction
          (List.Cons "id"%a (List.Cons "patient_id"%a (List.Cons "verification_status"%a List.Nil)))
          (Some "id"%a)
          (Some
            (Predicate.IsDistinctFrom
              (Operand.Attribute (Product.introduction "condition"%a "verification_status"%a))
              (Operand.Constant (Value.Text "refuted"%a))))))
    (List.Cons
      (Product.introduction "condition_coding"%a
        (Signature.Relation.introduction
          (List.Cons "condition_id"%a (List.Cons "system"%a (List.Cons "code"%a List.Nil)))
          None None))
      List.Nil))).

(* One counted row stands for one patient. *)
(* Illustration.grain *)
(* [Attribute] *)
Definition grain : Attribute := Product.introduction "p"%a "id"%a.

(* The count as drafted: the patients joined with their conditions and
 * with the codes of these, the codes filtered to the two of type 2
 * diabetes. The scan of condition reads refuted conditions too, and a
 * patient with two such conditions, or with one that carries both codes,
 * is counted twice.
 *)
(* Illustration.drafted *)
(* [Expression] *)
Definition drafted : Expression :=
  Expression.Aggregate List.Nil (List.Cons Aggregator.Count List.Nil)
    (Expression.Join
      (Product.introduction "c"%a "id"%a) (Product.introduction "cc"%a "condition_id"%a)
      (Expression.Join
        (Product.introduction "p"%a "id"%a) (Product.introduction "c"%a "patient_id"%a)
        (Expression.Scan "patient"%a "p"%a)
        (Expression.Scan "condition"%a "c"%a))
      (Expression.Filter
        (Predicate.Or
          (Predicate.Comparison Comparator.EqualTo
            (Operand.Attribute (Product.introduction "cc"%a "code"%a))
            (Operand.Constant (Value.Text "E11"%a)))
          (Predicate.Comparison Comparator.EqualTo
            (Operand.Attribute (Product.introduction "cc"%a "code"%a))
            (Operand.Constant (Value.Text "44054006"%a))))
        (Expression.Scan "condition_coding"%a "cc"%a))).

(* The count written with EXISTS: the patients for whom a condition that
 * is not refuted carries one of the codes. A semijoin keeps each patient
 * once however many such conditions and codes there are, and the scan of
 * condition is guarded.
 *)
(* Illustration.rewritten *)
(* [Expression] *)
Definition rewritten : Expression :=
  Expression.Aggregate List.Nil (List.Cons Aggregator.Count List.Nil)
    (Expression.SemiJoin
      (Product.introduction "p"%a "id"%a) (Product.introduction "c"%a "patient_id"%a)
      (Expression.Scan "patient"%a "p"%a)
      (Expression.Join
        (Product.introduction "c"%a "id"%a) (Product.introduction "cc"%a "condition_id"%a)
        (Expression.Filter
          (Predicate.IsDistinctFrom
            (Operand.Attribute (Product.introduction "c"%a "verification_status"%a))
            (Operand.Constant (Value.Text "refuted"%a)))
          (Expression.Scan "condition"%a "c"%a))
        (Expression.Filter
          (Predicate.Or
            (Predicate.Comparison Comparator.EqualTo
              (Operand.Attribute (Product.introduction "cc"%a "code"%a))
              (Operand.Constant (Value.Text "E11"%a)))
            (Predicate.Comparison Comparator.EqualTo
              (Operand.Attribute (Product.introduction "cc"%a "code"%a))
              (Operand.Constant (Value.Text "44054006"%a))))
          (Expression.Scan "condition_coding"%a "cc"%a)))).

(* The draft is rejected for the scan of condition, which is not guarded,
 * and for the first join, where the patient stops being a key: a patient
 * has several conditions, as [c.patient_id] is no key of condition. The
 * second join counts twice too, but by then no key of the grain is left
 * to lose, so it is not named.
 *)
(* Illustration.rejection *)
Theorem rejection
  : Admissibility.check signature grain drafted
    = List.Cons
        (Admissibility.Obstruction.Guard
          (Noninterference.Obstruction.UnguardedScan "condition"%a "c"%a))
        (List.Cons
          (Admissibility.Obstruction.UnkeyedJoin (Product.introduction "c"%a "patient_id"%a))
          List.Nil).
Proof.
  ipso (refl _).
Qed.

(* The rewritten count is admitted, and so it is admissible by
 * [Admissibility.checking.specification].
 *)
(* Illustration.acceptance *)
Theorem acceptance : Admissibility.check signature grain rewritten = List.Nil.
Proof.
  ipso (refl _).
Qed.

End Illustration. (* Illustration *)

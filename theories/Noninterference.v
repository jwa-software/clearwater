(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.All.
From JW Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.
From Clearwater Require Import Signature.
From Clearwater Require Import Expression.

Local Unset Elimination Schemes.

(* The first property: a query does not depend on the records that a
 * signature calls invalid. This file holds what stands in its way and the
 * check that finds it.
 *)
Module Noninterference. (* Noninterference *)

Module Obstruction. (* Noninterference.Obstruction *)

(* What stands in the way of the first property. [UnguardedScan r a]: the
 * scan of the relation [r] under the alias [a] is not directly under a
 * filter that keeps only its valid records. [UndeclaredRelation r]: the
 * signature declares no relation [r], so nothing is known of which of its
 * records are valid.
 *)
(* Noninterference.Obstruction.T *)
Inductive T : Type :=
  | UnguardedScan      : Ascii.String -> Ascii.String -> T
  | UndeclaredRelation : Ascii.String -> T.

Abbreviation Obstruction := T.

End Obstruction. (* Noninterference.Obstruction *)

Abbreviation Obstruction := Obstruction.T.

(* Every obstruction to the first property in an expression, in one pass.
 * A scan of a relation whose signature gives a predicate of validity must
 * stand directly under a filter that has every conjunct of that predicate,
 * read at the alias of the scan, among its own conjuncts. The two are
 * compared conjunct by conjunct because a validity is often a conjunction,
 * as two statuses excluded each by [IS DISTINCT FROM] so that a record with
 * no status still counts, and the conjuncts of a filter are taken apart,
 * so a conjunction is never one of them whole. Only the filter directly
 * above the scan counts, which can reject a query and never admits one
 * wrongly. A scan of
 * a relation all of whose records count needs no filter. The case of a scan
 * is written twice, once bare and once under a filter, so that no helper is
 * needed.
 * [s] is the signature and [e] the expression. Returns the obstructions,
 * left to right; the empty list when there is none.
 *)
(* Noninterference.obstructions *)
(* [Signature -> Expression -> List Obstruction] *)
Fixpoint obstructions (s : Signature) (e : Expression) {struct e} : List Obstruction :=
  match e with
  | Expression.Scan r a =>
      match Signature.find r s with
      | None     => (Obstruction.UndeclaredRelation r :: [])%list
      | Some rel =>
          match Signature.Relation.validity rel with
          | None   => []%list
          | Some _ => (Obstruction.UnguardedScan r a :: [])%list
          end
      end
  | Expression.Filter p e' =>
      match e' with
      | Expression.Scan r a =>
          match Signature.find r s with
          | None     => (Obstruction.UndeclaredRelation r :: [])%list
          | Some rel =>
              match Signature.Relation.validity rel with
              | None   => []%list
              | Some v =>
                  match List.fold.right
                          (fun (w : Predicate) (all : Bool) .
                             (List.fold.right
                                (fun (q : Predicate) (found : Bool) .
                                   (Predicate.equal_to w q || found)%bool)
                                false
                                (Predicate.conjuncts p)
                              && all)%bool)
                          true
                          (Predicate.conjuncts (Predicate.set_alias a v)) with
                  | true  => []%list
                  | false => (Obstruction.UnguardedScan r a :: [])%list
                  end
              end
          end
      | _ => obstructions s e'
      end
  | Expression.Join _ _ e1 e2 =>
      (obstructions s e1 ++ obstructions s e2)%list
  | Expression.Aggregate _ _ e' =>
      obstructions s e'
  end.

End Noninterference. (* Noninterference *)

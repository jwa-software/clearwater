(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.

Local Unset Elimination Schemes.

Module Signature. (* Signature *)

Module Relation. (* Signature.Relation *)

(* What a signature says of one relation: its columns, its key if it has
 * one, and which of its records are valid. The predicate of validity is
 * written over attributes whose alias is the name of the relation itself,
 * as [condition.verification_status]; a check reads it at the alias of each
 * scan by [Predicate.set_alias]. [None] for the validity says that every
 * record of the relation counts; [None] for the key, that the relation has
 * none. Whether the key is among the columns, and whether the predicate
 * speaks of these columns only, is not checked here.
 *)
(* Signature.Relation.T *)
Inductive T : Type :=
  | introduction : List Ascii.String -> Option Ascii.String -> Option Predicate -> T.

Abbreviation Relation := T.

(* The columns of a relation.
 * [r] is the relation. Returns its columns, in the order of the signature.
 *)
(* Signature.Relation.attributes *)
(* [Relation -> List Ascii.String] *)
Definition attributes := fun (r : Relation) .
  match r with
  | introduction cs _ _ => cs
  end.

(* The key of a relation: the column that no two of its records share.
 * [r] is the relation. Returns [Some] of the column, or [None] when the
 * relation has no key.
 *)
(* Signature.Relation.key *)
(* [Relation -> Option Ascii.String] *)
Definition key := fun (r : Relation) .
  match r with
  | introduction _ k _ => k
  end.

(* The predicate that a valid record of a relation satisfies.
 * [r] is the relation. Returns [Some] of the predicate, written over the
 * name of the relation, or [None] when every record counts.
 *)
(* Signature.Relation.validity *)
(* [Relation -> Option Predicate] *)
Definition validity := fun (r : Relation) .
  match r with
  | introduction _ _ v => v
  end.

End Relation. (* Signature.Relation *)

(* A signature, in the sense of logic: the relations of a data model, each
 * under its name, with its columns, its key and its validity. What an
 * engineer calls a schema. A map, so that no name occurs twice.
 *)
(* Signature.T *)
Abbreviation T := (Map.Sorted Ascii.String.compare Relation.T).

Abbreviation Signature := T.

(* The relation that a signature declares under a name.
 * [n] is the name and [s] the signature. Returns [Some] of the relation, or
 * [None] when [s] declares none under [n].
 *)
(* Signature.find *)
(* [Ascii.String -> Signature -> Option Relation] *)
Definition find := fun (n : Ascii.String) (s : Signature) .
  Map.Sorted.find n s.

(* Every predicate of validity in a signature is written over the name of
 * its own relation, which is what reading it at the alias of a scan
 * assumes. Reading a signature from a file checks it.
 * [s] is the signature. Holds when the validity of each relation of [s],
 * if it has one, is under the name of that relation.
 *)
(* Signature.Aliased *)
(* [Signature -> Prop] *)
Definition Aliased := fun (s : Signature) .
  forall (r : Ascii.String) (rel : Relation.T) (v : Predicate),
    find r s = Some rel -> Relation.validity rel = Some v -> Predicate.Aliased r v.

End Signature. (* Signature *)

Abbreviation Signature := Signature.T.

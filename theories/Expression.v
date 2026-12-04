(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.All.
From JW Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.

Local Unset Elimination Schemes.

Module Aggregator. (* Aggregator *)

(* What an aggregate of SQL computes over the rows of a group: [Count] is
 * [COUNT] with a star, the number of rows; [Sum], [Average], [Minimum] and
 * [Maximum] are [SUM], [AVG], [MIN] and [MAX] of an attribute. (The star is
 * not written here: in a comment of Rocq it would open a nested comment.)
 *)
(* Aggregator.T *)
Inductive T : Type :=
  | Count   : T
  | Sum     : Attribute -> T
  | Average : Attribute -> T
  | Minimum : Attribute -> T
  | Maximum : Attribute -> T.

Abbreviation Aggregator := T.

End Aggregator. (* Aggregator *)

Abbreviation Aggregator := Aggregator.T.

Module Expression. (* Expression *)

(* The core language that a query of SQL is elaborated into: an expression
 * of the algebra of relations. [Scan r a] reads the relation named [r] under
 * the alias [a]; [Filter p e] keeps the rows of [e] for which [p] is true;
 * [Join a b e1 e2] pairs a row of [e1] with a row of [e2] where the
 * attribute [a] of the first equals the attribute [b] of the second;
 * [Aggregate ks gs e] groups the rows of [e] by the attributes [ks] and
 * computes the aggregators [gs] over each group. A query is an [Aggregate].
 * What the operators compute is not given here.
 *)
(* Expression.T *)
Inductive T : Type :=
  | Scan      : Ascii.String -> Ascii.String -> T
  | Filter    : Predicate -> T -> T
  | Join      : Attribute -> Attribute -> T -> T -> T
  | Aggregate : List Attribute -> List Aggregator -> T -> T.

Abbreviation Expression := T.

(* The eliminator that [match ... per] takes, written out. [Filter] and
 * [Aggregate] have one expression and [Join] two, so their steps take a
 * hypothesis for each, stated right after the expression it is about.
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
      (forall (e : Expression), P e)
  := fun (P : Expression -> Prop)
      (scan : forall (r : Ascii.String) (a : Ascii.String), P (Scan r a))
      (filter : forall (p : Predicate) (e : Expression), P e -> P (Filter p e))
      (join : forall (a : Attribute) (b : Attribute) (e1 : Expression), P e1 ->
                forall (e2 : Expression), P e2 -> P (Join a b e1 e2))
      (aggregate : forall (ks : List Attribute) (gs : List Aggregator) (e : Expression),
                     P e -> P (Aggregate ks gs e)) .
      fix go (e : Expression) : P e :=
        match e with
        | Scan r a            => scan r a
        | Filter p e'         => filter p e' (go e')
        | Join a b e1 e2      => join a b e1 (go e1) e2 (go e2)
        | Aggregate ks gs e'  => aggregate ks gs e' (go e')
        end.

End Expression. (* Expression *)

Abbreviation Expression := Expression.T.

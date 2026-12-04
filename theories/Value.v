(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.All.
From JW Require Import Coding.All.

Local Unset Elimination Schemes.

Module Value. (* Value *)

(* What one cell of a table holds: an integer, a text, a truth value, or
 * [Null], the mark that the cell holds no value.
 *)
(* Value.T *)
Inductive T : Type :=
  | Number : Integer -> T
  | Text   : Ascii.String -> T
  | Truth  : Bool -> T
  | Null   : T.

Abbreviation Value := T.

(* Whether two values are the same piece of data: of the same kind, with an
 * equal content. [Null] is equal to [Null]. This is the equality by which a
 * check tells two predicates of a query apart as written; it is not the [=]
 * of SQL, under which a comparison with NULL is unknown.
 * [v] is the first value and [w] the second. Returns [true] exactly when the
 * two are the same value.
 *)
(* Value.equal_to *)
(* [Value -> Value -> Bool] *)
Definition equal_to := fun (v : Value) (w : Value) .
  match v, w with
  | Number m, Number n => Comparable.equal_to m n
  | Text s,   Text t   => Comparable.equal_to s t
  | Truth a,  Truth b  => Comparable.equal_to a b
  | Null,     Null     => true
  | _,        _        => false
  end.

Module equality. (* Value.equality *)

(* Value.equality.reflection *)
Theorem reflection
  : forall (v : Value) (w : Value),
      equal_to v w = true <-> v = w.
Proof.
  intros v w.
  divide et impera.
  - intro e.
    match &v with | m | s | a | end.
    + match &w with | n | t | b | end.
      * simpl equal_to in &e.
        leibniz (modus aequans (Comparable.reflection &m &n), &e) in |- *.
        quod idem est.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        ex &e quodlibet.
    + match &w with | n | t | b | end.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        leibniz (modus aequans (Comparable.reflection &s &t), &e) in |- *.
        quod idem est.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        ex &e quodlibet.
    + match &w with | n | t | b | end.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        leibniz (modus aequans (Comparable.reflection &a &b), &e) in |- *.
        quod idem est.
      * simpl equal_to in &e.
        ex &e quodlibet.
    + match &w with | n | t | b | end.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    match &v with | m | s | a | end.
    + simpl equal_to in |- *.
      ipso (modus aequans (Comparable.reflection &m &m), (Identity.reflexivity &m)).
    + simpl equal_to in |- *.
      ipso (modus aequans (Comparable.reflection &s &s), (Identity.reflexivity &s)).
    + simpl equal_to in |- *.
      ipso (modus aequans (Comparable.reflection &a &a), (Identity.reflexivity &a)).
    + simpl equal_to in |- *.
      quod idem est.
Qed.

End equality. (* Value.equality *)

(* Values can be told apart, by [equal_to]. *)
Instance Value_comparable
  : Comparable Value :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Value. (* Value *)

Abbreviation Value := Value.T.

#[export] Existing Instance Value.Value_comparable.

Module Attribute. (* Attribute *)

(* An attribute of a query: the alias of the relation that it comes from,
 * and a column of that relation, as [p.id] is the column [id] of the
 * relation that the query calls [p]. A pair of two texts, so that the
 * equality and the order of pairs in JW serve it.
 *)
(* Attribute.T *)
Abbreviation T := (Product Ascii.String Ascii.String).

Abbreviation Attribute := T.

(* The alias of the relation that an attribute comes from.
 * [a] is the attribute. Returns its alias, the [p] of [p.id].
 *)
(* Attribute.alias *)
(* [Attribute -> Ascii.String] *)
Definition alias := fun (a : Attribute) . Product.first a.

(* The column that an attribute names.
 * [a] is the attribute. Returns its column, the [id] of [p.id].
 *)
(* Attribute.column *)
(* [Attribute -> Ascii.String] *)
Definition column := fun (a : Attribute) . Product.second a.

(* The same column under another alias, as when a predicate written for a
 * relation is read at the alias that a query gives that relation.
 * [n] is the new alias and [a] the attribute. Returns the attribute with the
 * column of [a] and the alias [n].
 *)
(* Attribute.set_alias *)
(* [Ascii.String -> Attribute -> Attribute] *)
Definition set_alias := fun (n : Ascii.String) (a : Attribute) .
  Product.introduction n (column a).

End Attribute. (* Attribute *)

Abbreviation Attribute := Attribute.T.

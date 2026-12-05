(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.

Local Unset Elimination Schemes.

Local Open Scope principia_container_scope.

Module Operand. (* Operand *)

(* What stands on either side of a comparison in a predicate: an attribute
 * of the query, or a constant value written in it.
 *)
(* Operand.T *)
Inductive T : Type :=
  | Attribute : Attribute.T -> T
  | Constant  : Value -> T.

Abbreviation Operand := T.

(* Whether two operands are the same as written: both the same attribute,
 * or both the same constant.
 * [o] is the first operand and [p] the second. Returns [true] exactly when
 * the two are the same operand.
 *)
(* Operand.equal_to *)
(* [Operand -> Operand -> Bool] *)
Definition equal_to := fun (o : Operand) (p : Operand) .
  match o, p with
  | Attribute a, Attribute b => Comparable.equal_to a b
  | Constant  v,  Constant w => Comparable.equal_to v w
  | _,           _           => false
  end.

Module equality. (* Operand.equality *)

(* Operand.equality.reflection *)
Theorem reflection
  : forall (o : Operand) (p : Operand),
      equal_to o p = true <-> o = p.
Proof.
  intros o p.
  divide et impera.
  - intro e.
    match &o with | Attribute a | Constant v end.
    + match &p with | Attribute b | Constant w end.
      * simpl equal_to in &e.
        leibniz (modus aequans (Comparable.reflection &a &b), &e) in |- *.
        quod idem est.
      * simpl equal_to in &e.
        ex &e quodlibet.
    + match &p with | Attribute b | Constant w end.
      * simpl equal_to in &e.
        ex &e quodlibet.
      * simpl equal_to in &e.
        leibniz (modus aequans (Comparable.reflection &v &w), &e) in |- *.
        quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    match &o with | Attribute a | Constant v end.
    + simpl equal_to in |- *.
      ipso (modus aequans (Comparable.reflection &a &a), (Identity.reflexivity &a)).
    + simpl equal_to in |- *.
      ipso (modus aequans (Comparable.reflection &v &v), (Identity.reflexivity &v)).
Qed.

End equality. (* Operand.equality *)

(* An operand read under another alias: an attribute takes the alias, a
 * constant stays as it is.
 * [n] is the new alias and [o] the operand. Returns [o] with every alias in
 * it replaced by [n].
 *)
(* Operand.set_alias *)
(* [Ascii.String -> Operand -> Operand] *)
Definition set_alias := fun (n : Ascii.String) (o : Operand) .
  match o with
  | Attribute a => Attribute (Attribute.set_alias n a)
  | Constant v  => Constant v
  end.

(* The value of an operand in a tuple: for an attribute, the value that the
 * tuple gives it, and [Null] when the tuple gives it none; for a constant,
 * the constant.
 * [o] is the operand and [t] the tuple. Returns the value.
 *)
(* Operand.evaluate *)
(* [Operand -> Tuple -> Value] *)
Definition evaluate := fun (o : Operand) (t : Tuple) .
  match o with
  | Attribute a =>
      match Tuple.find a t with
      | Some v => v
      | None   => Value.Null
      end
  | Constant v  => v
  end.

(* An operand that names an attribute names one under the alias [r]; a
 * constant names none.
 * [r] is the alias and [o] the operand. Holds when the attribute of [o], if
 * any, is under [r].
 *)
(* Operand.Aliased *)
(* [Ascii.String -> Operand -> Prop] *)
Definition Aliased := fun (r : Ascii.String) (o : Operand) .
  match o with
  | Attribute x => Attribute.alias x = r
  | Constant _  => Verum
  end.

(* Operands can be told apart, by [equal_to]. *)
Instance Operand_comparable
  : Comparable Operand :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Operand. (* Operand *)

Abbreviation Operand := Operand.T.

#[export] Existing Instance Operand.Operand_comparable.

Module Comparator. (* Comparator *)

(* The six comparisons of SQL, [=], [<>], [<], [<=], [>] and [>=], named as
 * Principia names the tests of an order.
 *)
(* Comparator.T *)
Inductive T : Type :=
  | EqualTo              : T
  | NotEqualTo           : T
  | LessThan             : T
  | LessThanOrEqualTo    : T
  | GreaterThan          : T
  | GreaterThanOrEqualTo : T.

Abbreviation Comparator := T.

(* Whether two comparisons are the same one.
 * [c] is the first comparison and [d] the second. Returns [true] exactly when
 * the two are the same comparison.
 *)
(* Comparator.equal_to *)
(* [Comparator -> Comparator -> Bool] *)
Definition equal_to := fun (c : Comparator) (d : Comparator) .
  match c, d with
  | EqualTo,              EqualTo              => true
  | NotEqualTo,           NotEqualTo           => true
  | LessThan,             LessThan             => true
  | LessThanOrEqualTo,    LessThanOrEqualTo    => true
  | GreaterThan,          GreaterThan          => true
  | GreaterThanOrEqualTo, GreaterThanOrEqualTo => true
  | _,                    _                    => false
  end.

Module equality. (* Comparator.equality *)

(* Comparator.equality.reflection *)
Theorem reflection
  : forall (c : Comparator) (d : Comparator),
      equal_to c d = true <-> c = d.
Proof.
  intros c d.
  divide et impera.
  - intro e.
    match &c with | | | | | | end.
    + match &d with | | | | | | end.
      * quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + match &d with | | | | | | end.
      * simpl equal_to in &e. ex &e quodlibet.
      * quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + match &d with | | | | | | end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + match &d with | | | | | | end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + match &d with | | | | | | end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
    + match &d with | | | | | | end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    match &c with | | | | | | end; simpl equal_to in |- *; quod idem est.
Qed.

End equality. (* Comparator.equality *)

(* Whether a comparison holds of two values that stand to each other as [r]
 * says.
 * [c] is the comparison and [r] how the first value stands to the second.
 * Returns [true] exactly when [c] holds, as [LessThanOrEqualTo] holds of
 * [Less] and of [Equal].
 *)
(* Comparator.holds *)
(* [Comparator -> Comparison -> Bool] *)
Definition holds := fun (c : Comparator) (r : Comparison) .
  match c, r with
  | EqualTo,              Comparison.Equal   => true
  | NotEqualTo,           Comparison.Less    => true
  | NotEqualTo,           Comparison.Greater => true
  | LessThan,             Comparison.Less    => true
  | LessThanOrEqualTo,    Comparison.Less    => true
  | LessThanOrEqualTo,    Comparison.Equal   => true
  | GreaterThan,          Comparison.Greater => true
  | GreaterThanOrEqualTo, Comparison.Greater => true
  | GreaterThanOrEqualTo, Comparison.Equal   => true
  | _,                    _                  => false
  end.

(* The truth value of a comparison of two values, as SQL gives it: unknown
 * when either value is [Null], and unknown for two values of different
 * kinds, which the model does not compare. Two values of one kind stand as
 * [Value.compare] says, which within a kind is the order of SQL.
 * [c] is the comparison, [v] the value on its left and [w] the value on its
 * right. Returns the truth value of [v] compared with [w] by [c].
 *)
(* Comparator.evaluate *)
(* [Comparator -> Value -> Value -> Kleene3] *)
Definition evaluate := fun (c : Comparator) (v : Value) (w : Value) .
  match v, w with
  | Value.Number _, Value.Number _
  | Value.Text _,   Value.Text _
  | Value.Truth _,  Value.Truth _  => Kleene3.convert.from.bool (holds c (Value.compare v w))
  | _,              _              => Kleene3.unknown
  end.

(* Comparisons can be told apart, by [equal_to]. *)
Instance Comparator_comparable
  : Comparable Comparator :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Comparator. (* Comparator *)

Abbreviation Comparator := Comparator.T.

#[export] Existing Instance Comparator.Comparator_comparable.

Module Predicate. (* Predicate *)

(* A condition on the attributes of a query, as SQL writes it in [WHERE] and
 * in [ON]. [Comparison c a b] is [a] compared with [b] by [c]; [IsNull a] is
 * [a IS NULL]; [IsDistinctFrom a b] is [a IS DISTINCT FROM b]; [And], [Or]
 * and [Not] are the connectives of SQL. An [IN] over a list of constants is
 * written as an [Or] of [EqualTo] comparisons. The truth value of a predicate
 * in a tuple is given by [evaluate].
 *)
(* Predicate.T *)
Inductive T : Type :=
  | Comparison     : Comparator -> Operand -> Operand -> T
  | IsNull         : Operand -> T
  | IsDistinctFrom : Operand -> Operand -> T
  | And            : T -> T -> T
  | Or             : T -> T -> T
  | Not            : T -> T.

Abbreviation Predicate := T.

(* The eliminator that [match ... per] takes, written out. [And] and [Or]
 * have two predicates and [Not] one, so their steps take a hypothesis for
 * each, stated right after the predicate it is about.
 *)
(* Predicate.induction *)
Definition induction
  : forall (P : Predicate -> Prop),
      (forall (c : Comparator) (a : Operand) (b : Operand), P (Comparison c a b)) ->
      (forall (a : Operand), P (IsNull a)) ->
      (forall (a : Operand) (b : Operand), P (IsDistinctFrom a b)) ->
      (forall (p : Predicate), P p -> forall (q : Predicate), P q -> P (And p q)) ->
      (forall (p : Predicate), P p -> forall (q : Predicate), P q -> P (Or p q)) ->
      (forall (p : Predicate), P p -> P (Not p)) ->
      (forall (p : Predicate), P p)
  := fun (P : Predicate -> Prop)
      (comparison : forall (c : Comparator) (a : Operand) (b : Operand),
                      P (Comparison c a b))
      (nullity : forall (a : Operand), P (IsNull a))
      (distinction : forall (a : Operand) (b : Operand), P (IsDistinctFrom a b))
      (conjunction : forall (p : Predicate), P p ->
                       forall (q : Predicate), P q -> P (And p q))
      (disjunction : forall (p : Predicate), P p ->
                       forall (q : Predicate), P q -> P (Or p q))
      (negation : forall (p : Predicate), P p -> P (Not p)) .
      fix go (p : Predicate) : P p :=
        match p with
        | Comparison c a b   => comparison c a b
        | IsNull a           => nullity a
        | IsDistinctFrom a b => distinction a b
        | And q r            => conjunction q (go q) r (go r)
        | Or q r             => disjunction q (go q) r (go r)
        | Not q              => negation q (go q)
        end.

(* Whether two predicates are the same as written: the same connectives in
 * the same places, over the same comparisons of the same operands. Two
 * predicates that differ only in the order of the operands of an [And] are
 * two predicates.
 * [p] is the first predicate and [q] the second. Returns [true] exactly when
 * the two are the same predicate.
 *)
(* Predicate.equal_to *)
(* [Predicate -> Predicate -> Bool] *)
Fixpoint equal_to (p : Predicate) (q : Predicate) {struct p} : Bool :=
  match p, q with
  | Comparison c1 a1 b1, Comparison c2 a2 b2 =>
      (Comparator.equal_to c1 c2
       && (Operand.equal_to a1 a2 && Operand.equal_to b1 b2))%bool
  | IsNull a1, IsNull a2 =>
      Operand.equal_to a1 a2
  | IsDistinctFrom a1 b1, IsDistinctFrom a2 b2 =>
      (Operand.equal_to a1 a2 && Operand.equal_to b1 b2)%bool
  | And p1 q1, And p2 q2 =>
      (equal_to p1 p2 && equal_to q1 q2)%bool
  | Or p1 q1, Or p2 q2 =>
      (equal_to p1 p2 && equal_to q1 q2)%bool
  | Not p1, Not p2 =>
      equal_to p1 p2
  | _, _ =>
      false
  end.

Module equality. (* Predicate.equality *)

(* Predicate.equality.reflection *)
Theorem reflection
  : forall (p : Predicate) (q : Predicate),
      equal_to p q = true <-> p = q.
Proof.
  intros p.
  match &p with
  | Comparison c1 a1 b1
  | IsNull a1
  | IsDistinctFrom a1 b1
  | And (p1 by IHp) (q1 by IHq)
  | Or (p1 by IHp) (q1 by IHq)
  | Not (p1 by IHp)
  end per Predicate.induction.
  - intros q.
    divide et impera.
    + intro e.
      match &q with
      | Comparison c2 a2 b2
      | IsNull a2
      | IsDistinctFrom a2 b2
      | And p2 q2
      | Or p2 q2
      | Not p2
      end.
      * simpl equal_to in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s.
        match &s with | ec eab end.
        modus aequans (Bool.conjunction.truth.specification _ _), &eab |- t.
        match &t with | ea eb end.
        leibniz
          (modus aequans (Comparator.equality.reflection &c1 &c2), &ec),
          (modus aequans (Operand.equality.reflection &a1 &a2), &ea),
          (modus aequans (Operand.equality.reflection &b1 &b2), &eb)
          in |- *.
        quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + intro e.
      leibniz <- &e in |- *.
      simpl equal_to in |- *.
      leibniz
        (modus aequans (Comparator.equality.reflection &c1 &c1), (Identity.reflexivity &c1)),
        (modus aequans (Operand.equality.reflection &a1 &a1), (Identity.reflexivity &a1)),
        (modus aequans (Operand.equality.reflection &b1 &b1), (Identity.reflexivity &b1))
        in |- *.
      simpl in |- *.
      quod idem est.
  - intros q.
    divide et impera.
    + intro e.
      match &q with
      | Comparison c2 a2 b2
      | IsNull a2
      | IsDistinctFrom a2 b2
      | And p2 q2
      | Or p2 q2
      | Not p2
      end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e.
        leibniz (modus aequans (Operand.equality.reflection &a1 &a2), &e) in |- *.
        quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + intro e.
      leibniz <- &e in |- *.
      simpl equal_to in |- *.
      ipso (modus aequans (Operand.equality.reflection &a1 &a1), (Identity.reflexivity &a1)).
  - intros q.
    divide et impera.
    + intro e.
      match &q with
      | Comparison c2 a2 b2
      | IsNull a2
      | IsDistinctFrom a2 b2
      | And p2 q2
      | Or p2 q2
      | Not p2
      end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s.
        match &s with | ea eb end.
        leibniz
          (modus aequans (Operand.equality.reflection &a1 &a2), &ea),
          (modus aequans (Operand.equality.reflection &b1 &b2), &eb)
          in |- *.
        quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + intro e.
      leibniz <- &e in |- *.
      simpl equal_to in |- *.
      leibniz
        (modus aequans (Operand.equality.reflection &a1 &a1), (Identity.reflexivity &a1)),
        (modus aequans (Operand.equality.reflection &b1 &b1), (Identity.reflexivity &b1))
        in |- *.
      simpl in |- *.
      quod idem est.
  - intros q.
    divide et impera.
    + intro e.
      match &q with
      | Comparison c2 a2 b2
      | IsNull a2
      | IsDistinctFrom a2 b2
      | And p2 q2
      | Or p2 q2
      | Not p2
      end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s.
        match &s with | ep eq end.
        leibniz
          (modus aequans (&IHp &p2), &ep),
          (modus aequans (&IHq &q2), &eq)
          in |- *.
        quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
    + intro e.
      leibniz <- &e in |- *.
      simpl in |- *.
      leibniz
        (modus aequans (&IHp &p1), (Identity.reflexivity &p1)),
        (modus aequans (&IHq &q1), (Identity.reflexivity &q1))
        in |- *.
      simpl in |- *.
      quod idem est.
  - intros q.
    divide et impera.
    + intro e.
      match &q with
      | Comparison c2 a2 b2
      | IsNull a2
      | IsDistinctFrom a2 b2
      | And p2 q2
      | Or p2 q2
      | Not p2
      end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s.
        match &s with | ep eq end.
        leibniz
          (modus aequans (&IHp &p2), &ep),
          (modus aequans (&IHq &q2), &eq)
          in |- *.
        quod idem est.
      * simpl equal_to in &e. ex &e quodlibet.
    + intro e.
      leibniz <- &e in |- *.
      simpl in |- *.
      leibniz
        (modus aequans (&IHp &p1), (Identity.reflexivity &p1)),
        (modus aequans (&IHq &q1), (Identity.reflexivity &q1))
        in |- *.
      simpl in |- *.
      quod idem est.
  - intros q.
    divide et impera.
    + intro e.
      match &q with
      | Comparison c2 a2 b2
      | IsNull a2
      | IsDistinctFrom a2 b2
      | And p2 q2
      | Or p2 q2
      | Not p2
      end.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e. ex &e quodlibet.
      * simpl equal_to in &e.
        leibniz (modus aequans (&IHp &p2), &e) in |- *.
        quod idem est.
    + intro e.
      leibniz <- &e in |- *.
      simpl in |- *.
      ipso (modus aequans (&IHp &p1), (Identity.reflexivity &p1)).
Qed.

End equality. (* Predicate.equality *)

(* Predicates can be told apart, by [equal_to]. *)
Instance Predicate_comparable
  : Comparable Predicate :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

(* A predicate read under another alias: every attribute in it takes the
 * alias. A predicate of validity is written once, in a signature, over the
 * name of its relation, and is read so at the alias of each scan.
 * [n] is the new alias and [p] the predicate. Returns [p] with every alias
 * in it replaced by [n].
 *)
(* Predicate.set_alias *)
(* [Ascii.String -> Predicate -> Predicate] *)
Fixpoint set_alias (n : Ascii.String) (p : Predicate) : Predicate :=
  match p with
  | Comparison c a b   => Comparison c (Operand.set_alias n a) (Operand.set_alias n b)
  | IsNull a           => IsNull (Operand.set_alias n a)
  | IsDistinctFrom a b => IsDistinctFrom (Operand.set_alias n a) (Operand.set_alias n b)
  | And q r            => And (set_alias n q) (set_alias n r)
  | Or q r             => Or (set_alias n q) (set_alias n r)
  | Not q              => Not (set_alias n q)
  end.

(* The conjuncts of a predicate: the predicates that its [And]s join, left to
 * right, each of them no [And] itself; a predicate that is no [And] is its
 * own one conjunct. A check asks whether a predicate is among them.
 * [p] is the predicate. Returns its conjuncts as a list.
 *)
(* Predicate.conjuncts *)
(* [Predicate -> List Predicate] *)
Fixpoint conjuncts (p : Predicate) : List Predicate :=
  match p with
  | And q r => (conjuncts q ++ conjuncts r)%list
  | _       => (p :: [])%list
  end.

(* The truth value of a predicate in a tuple, in the three-valued logic of
 * SQL. [IS NULL] and [IS DISTINCT FROM] are never unknown, and two values
 * are distinct exactly when they are not the same value, so that two [Null]s
 * are not distinct.
 * [p] is the predicate and [t] the tuple. Returns the truth value.
 *)
(* Predicate.evaluate *)
(* [Predicate -> Tuple -> Kleene3] *)
Fixpoint evaluate (p : Predicate) (t : Tuple) {struct p} : Kleene3 :=
  match p with
  | Comparison c a b   => Comparator.evaluate c (Operand.evaluate a t) (Operand.evaluate b t)
  | IsNull a           =>
      Kleene3.convert.from.bool (Value.equal_to (Operand.evaluate a t) Value.Null)
  | IsDistinctFrom a b =>
      Kleene3.convert.from.bool
        (Bool.negate (Value.equal_to (Operand.evaluate a t) (Operand.evaluate b t)))
  | And q r            => Kleene3.and (evaluate q t) (evaluate r t)
  | Or q r             => Kleene3.or (evaluate q t) (evaluate r t)
  | Not q              => Kleene3.negate (evaluate q t)
  end.

(* The indicator of a predicate: [one] at a tuple in which the predicate is
 * true, and [zero] where it is false or unknown, so that a filter keeps a
 * tuple by multiplying its annotation by the indicator.
 * [zero] and [one] are those of a semiring, [p] is the predicate and [t] the
 * tuple. Returns [one] or [zero].
 *)
(* Predicate.indicator *)
(* [forall {K : Type}, K -> K -> Predicate -> Tuple -> K] *)
Definition indicator := fun {K : Type} (zero : K) (one : K) (p : Predicate) (t : Tuple) .
  Support.iverson zero one (Kleene3.test.true (evaluate p t)).

(* Every attribute of a predicate is under one alias, as a predicate of
 * validity is written over the name of its relation.
 * [r] is the alias and [p] the predicate. Holds when each operand of [p]
 * that names an attribute names one under [r].
 *)
(* Predicate.Aliased *)
(* [Ascii.String -> Predicate -> Prop] *)
Fixpoint Aliased (r : Ascii.String) (p : Predicate) : Prop :=
  match p with
  | Comparison _ a b   => Operand.Aliased r a /\ Operand.Aliased r b
  | IsNull a           => Operand.Aliased r a
  | IsDistinctFrom a b => Operand.Aliased r a /\ Operand.Aliased r b
  | And q s            => Aliased r q /\ Aliased r s
  | Or q s             => Aliased r q /\ Aliased r s
  | Not q              => Aliased r q
  end.

Module evaluation. (* Predicate.evaluation *)

(* A predicate and a tuple under one alias keep their truth value when both
 * are set under another: a predicate of validity, read at the alias of a
 * scan, is true of a record as the scan gives it exactly when it is true
 * of the record as stored.
 *)
(* Predicate.evaluation.renaming *)
Theorem renaming
  : forall (r : Ascii.String) (n : Ascii.String) (p : Predicate) (t : Tuple),
      Aliased r p -> Tuple.Aliased r t ->
      evaluate (set_alias n p) (Tuple.set_alias n t) = evaluate p t.
Proof.
  intros r n p t.
  lemma operand
    : forall (o : Operand), Operand.Aliased &r o -> Tuple.Aliased &r &t ->
        Operand.evaluate (Operand.set_alias &n o) (Tuple.set_alias &n &t) = Operand.evaluate o &t.
  { intros o ho ht.
    match &o with | x | v end.
    - simpl Operand.set_alias, Operand.evaluate in |- *.
      simpl Operand.Aliased in &ho.
      leibniz (Tuple.finding.renaming &r &n &x &t &ho &ht) in |- *.
      quod idem est.
    - simpl Operand.set_alias, Operand.evaluate in |- *.
      quod idem est. }
  match &p with
  | Comparison c a b
  | IsNull a
  | IsDistinctFrom a b
  | And (q by IHq) (s by IHs)
  | Or (q by IHq) (s by IHs)
  | Not (q by IHq)
  end per Predicate.induction.
  - intros hp ht.
    simpl in &hp.
    match &hp with | ha hb end.
    simpl in |- *.
    leibniz (&operand &a &ha &ht), (&operand &b &hb &ht) in |- *.
    quod idem est.
  - intros hp ht.
    simpl in &hp.
    simpl in |- *.
    leibniz (&operand &a &hp &ht) in |- *.
    quod idem est.
  - intros hp ht.
    simpl in &hp.
    match &hp with | ha hb end.
    simpl in |- *.
    leibniz (&operand &a &ha &ht), (&operand &b &hb &ht) in |- *.
    quod idem est.
  - intros hp ht.
    simpl in &hp.
    match &hp with | h1 h2 end.
    simpl in |- *.
    leibniz (&IHq &h1 &ht), (&IHs &h2 &ht) in |- *.
    quod idem est.
  - intros hp ht.
    simpl in &hp.
    match &hp with | h1 h2 end.
    simpl in |- *.
    leibniz (&IHq &h1 &ht), (&IHs &h2 &ht) in |- *.
    quod idem est.
  - intros hp ht.
    simpl in &hp.
    simpl in |- *.
    leibniz (&IHq &hp &ht) in |- *.
    quod idem est.
Qed.

(* A predicate is true exactly when each of its conjuncts is: [AND] is
 * true only when both sides are, in three-valued logic as in two.
 *)
(* Predicate.evaluation.conjuncts *)
Theorem conjuncts
  : forall (p : Predicate) (t : Tuple),
      Kleene3.test.true (evaluate p t) = true <->
      (forall (w : Predicate), conjuncts p contains_member w ->
         Kleene3.test.true (evaluate w t) = true).
Proof.
  intros p t.
  match &p with
  | Comparison c a b
  | IsNull a
  | IsDistinctFrom a b
  | And (q by IHq) (s by IHs)
  | Or (q by IHq) (s by IHs)
  | Not (q by IHq)
  end per Predicate.induction.
  - simpl conjuncts in |- *.
    divide et impera.
    + intros h w m.
      simpl in &m.
      match &m with | e | f end.
      * leibniz &e in |- *. ipso &h.
      * ex &f quodlibet.
    + intro h.
      ipso (&h _ (disjoin (refl _), _)).
  - simpl conjuncts in |- *.
    divide et impera.
    + intros h w m.
      simpl in &m.
      match &m with | e | f end.
      * leibniz &e in |- *. ipso &h.
      * ex &f quodlibet.
    + intro h.
      ipso (&h _ (disjoin (refl _), _)).
  - simpl conjuncts in |- *.
    divide et impera.
    + intros h w m.
      simpl in &m.
      match &m with | e | f end.
      * leibniz &e in |- *. ipso &h.
      * ex &f quodlibet.
    + intro h.
      ipso (&h _ (disjoin (refl _), _)).
  - lemma ec : conjuncts (And &q &s) = (conjuncts &q ++ conjuncts &s)%list.
    { simpl in |- *. quod idem est. }
    lemma ev : evaluate (And &q &s) &t = Kleene3.and (evaluate &q &t) (evaluate &s &t).
    { simpl in |- *. quod idem est. }
    leibniz &ec, &ev in |- *.
    leibniz (Kleene3.testing.truth.conjunction (evaluate &q &t) (evaluate &s &t)) in |- *.
    divide et impera.
    + intros h w m.
      modus aequans (Bool.conjunction.truth.specification _ _), &h |- h12.
      match &h12 with | h1 h2 end.
      modus aequans
        (List.membership.distributivity.over.concatenation &w (conjuncts &q) (conjuncts &s)),
        &m |- m12.
      match &m12 with | m1 | m2 end.
      * ipso ((modus aequans &IHq, &h1) &w &m1).
      * ipso ((modus aequans &IHs, &h2) &w &m2).
    + intro h.
      lemma h1 : Kleene3.test.true (evaluate &q &t) = true.
      { ipso
          (modus aequans &IHq,
            (fun (w : Predicate) (m : conjuncts &q contains_member w) .
              &h w
                (modus aequans
                  (List.membership.distributivity.over.concatenation
                    w (conjuncts &q) (conjuncts &s)),
                  (disjoin m, _)))). }
      lemma h2 : Kleene3.test.true (evaluate &s &t) = true.
      { ipso
          (modus aequans &IHs,
            (fun (w : Predicate) (m : conjuncts &s contains_member w) .
              &h w
                (modus aequans
                  (List.membership.distributivity.over.concatenation
                    w (conjuncts &q) (conjuncts &s)),
                  (disjoin _, m)))). }
      ipso (modus aequans (Bool.conjunction.truth.specification _ _), (conjoin &h1, &h2)).
  - simpl conjuncts in |- *.
    divide et impera.
    + intros h w m.
      simpl in &m.
      match &m with | e | f end.
      * leibniz &e in |- *. ipso &h.
      * ex &f quodlibet.
    + intro h.
      ipso (&h _ (disjoin (refl _), _)).
  - simpl conjuncts in |- *.
    divide et impera.
    + intros h w m.
      simpl in &m.
      match &m with | e | f end.
      * leibniz &e in |- *. ipso &h.
      * ex &f quodlibet.
    + intro h.
      ipso (&h _ (disjoin (refl _), _)).
Qed.

End evaluation. (* Predicate.evaluation *)

End Predicate. (* Predicate *)

Abbreviation Predicate := Predicate.T.

#[export] Existing Instance Predicate.Predicate_comparable.

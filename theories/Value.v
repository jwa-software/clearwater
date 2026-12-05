(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.

Local Unset Elimination Schemes.

Module Value. (* Value *)

(* What one cell of a table holds: a number, a text, a truth value, or
 * [Null], the mark that the cell holds no value. A number is a rational,
 * so that an average has a value; an integer is the rational over one. It
 * is Principia's rational on binary numbers, so that a program extracted from
 * these definitions computes with it at a usable speed.
 *)
(* Value.T *)
Inductive T : Type :=
  | Number : Rational.Fast.T -> T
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

(* A total order on values, so that a tuple of them can key a sorted map.
 * Across kinds the order means nothing: [Null], then truth values, then
 * numbers, then texts. Within a kind it is the order of SQL: numbers by
 * size, [false] before [true], texts byte by byte, which is PostgreSQL's
 * order of texts under the collation "C".
 * [v] is the first value and [w] the second. Returns how [v] stands to [w].
 *)
(* Value.compare *)
(* [Value -> Value -> Comparison] *)
Definition compare := fun (v : Value) (w : Value) .
  match v, w with
  | Null,     Null     => Comparison.Equal
  | Null,     _        => Comparison.Less
  | _,        Null     => Comparison.Greater
  | Truth a,  Truth b  =>
      match a, b with
      | Bool.true,  Bool.true  => Comparison.Equal
      | Bool.true,  Bool.false => Comparison.Greater
      | Bool.false, Bool.true  => Comparison.Less
      | Bool.false, Bool.false => Comparison.Equal
      end
  | Truth _,  _        => Comparison.Less
  | _,        Truth _  => Comparison.Greater
  | Number m, Number n => Rational.Fast.compare m n
  | Number _, Text _   => Comparison.Less
  | Text _,   Number _ => Comparison.Greater
  | Text s,   Text t   => Ascii.String.compare s t
  end.

(* [v] comes before [w] in the order of [compare]. *)
(* Value.LessThan *)
(* [Value -> Value -> Prop] *)
Definition LessThan := fun (v : Value) (w : Value) . compare v w = Comparison.Less.

Module order. (* Value.order *)

Module strict. (* Value.order.strict *)

(* Value.order.strict.transitivity *)
Theorem transitivity
  : forall {l : Value} {m : Value} {n : Value},
      LessThan l m -> LessThan m n -> LessThan l n.
Proof.
  intros l m n h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  match &l with | a | s | b | end.
  - match &m with | c | t | d | end.
    + match &n with | e | u | f | end.
      * simpl compare in &h1, &h2 |- *.
        match (Rational.Fast.comparison.specification &a &c) with | s1 _ end.
        match (Rational.Fast.comparison.specification &c &e) with | s2 _ end.
        match (Rational.Fast.comparison.specification &a &e) with | s3 _ end.
        ipso
          (modus aequans s3,
            (Rational.Fast.order.strict.transitivity _ _ _
              (modus aequans s1, &h1) (modus aequans s2, &h2))).
      * simpl compare in |- *. quod idem est.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + match &n with | e | u | f | end.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in |- *. quod idem est.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + simpl compare in &h1. ex &h1 quodlibet.
    + simpl compare in &h1. ex &h1 quodlibet.
  - match &m with | c | t | d | end.
    + simpl compare in &h1. ex &h1 quodlibet.
    + match &n with | e | u | f | end.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h1, &h2 |- *.
        match (Ascii.String.comparison.specification &s &t) with | s1 _ end.
        match (Ascii.String.comparison.specification &t &u) with | s2 _ end.
        match (Ascii.String.comparison.specification &s &u) with | s3 _ end.
        ipso
          (modus aequans s3,
            (Ascii.String.order.strict.transitivity
              (modus aequans s1, &h1) (modus aequans s2, &h2))).
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + simpl compare in &h1. ex &h1 quodlibet.
    + simpl compare in &h1. ex &h1 quodlibet.
  - match &m with | c | t | d | end.
    + match &n with | e | u | f | end.
      * simpl compare in |- *. quod idem est.
      * simpl compare in |- *. quod idem est.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + match &n with | e | u | f | end.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in |- *. quod idem est.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + match &n with | e | u | f | end.
      * simpl compare in |- *. quod idem est.
      * simpl compare in |- *. quod idem est.
      * (* Of two truth values only [false] comes before [true], so no three
         * stand in a row. *)
        match &b with | | end; match &d with | | end; simpl compare in &h1.
        -- ex &h1 quodlibet.
        -- ex &h1 quodlibet.
        -- match &f with | | end; simpl compare in &h2; ex &h2 quodlibet.
        -- ex &h1 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + simpl compare in &h1. ex &h1 quodlibet.
  - match &m with | c | t | d | end.
    + match &n with | e | u | f | end.
      * simpl compare in |- *. quod idem est.
      * simpl compare in |- *. quod idem est.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + match &n with | e | u | f | end.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in |- *. quod idem est.
      * simpl compare in &h2. ex &h2 quodlibet.
      * simpl compare in &h2. ex &h2 quodlibet.
    + match &n with | e | u | f | end.
      * simpl compare in |- *. quod idem est.
      * simpl compare in |- *. quod idem est.
      * simpl compare in |- *. quod idem est.
      * simpl compare in &h2. ex &h2 quodlibet.
    + simpl compare in &h1. ex &h1 quodlibet.
Qed.

End strict. (* Value.order.strict *)

End order. (* Value.order *)

Module comparison. (* Value.comparison *)

(* Value.comparison.specification *)
Theorem specification
  : forall (v : Value) (w : Value),
      (compare v w = Comparison.Less <-> LessThan v w) /\ (compare v w = Comparison.Equal <-> v = w).
Proof.
  intros v w.
  divide et impera.
  - divide et impera; intro e; ipso &e.
  - divide et impera.
    + intro e.
      match &v with | a | s | b | end.
      * match &w with | c | t | d | end.
        -- simpl compare in &e.
           match (Rational.Fast.comparison.specification &a &c) with | _ q end.
           leibniz (modus aequans &q, &e) in |- *.
           quod idem est.
        -- simpl compare in &e. ex &e quodlibet.
        -- simpl compare in &e. ex &e quodlibet.
        -- simpl compare in &e. ex &e quodlibet.
      * match &w with | c | t | d | end.
        -- simpl compare in &e. ex &e quodlibet.
        -- simpl compare in &e.
           match (Ascii.String.comparison.specification &s &t) with | _ q end.
           leibniz (modus aequans &q, &e) in |- *.
           quod idem est.
        -- simpl compare in &e. ex &e quodlibet.
        -- simpl compare in &e. ex &e quodlibet.
      * match &w with | c | t | d | end.
        -- simpl compare in &e. ex &e quodlibet.
        -- simpl compare in &e. ex &e quodlibet.
        -- match &b with | | end; match &d with | | end; simpl compare in &e.
           ++ quod idem est.
           ++ ex &e quodlibet.
           ++ ex &e quodlibet.
           ++ quod idem est.
        -- simpl compare in &e. ex &e quodlibet.
      * match &w with | c | t | d | end.
        -- simpl compare in &e. ex &e quodlibet.
        -- simpl compare in &e. ex &e quodlibet.
        -- simpl compare in &e. ex &e quodlibet.
        -- quod idem est.
    + intro e.
      leibniz <- &e in |- *.
      match &v with | a | s | b | end.
      * simpl compare in |- *.
        match (Rational.Fast.comparison.specification &a &a) with | _ q end.
        ipso (modus aequans &q, (Identity.reflexivity &a)).
      * simpl compare in |- *.
        match (Ascii.String.comparison.specification &s &s) with | _ q end.
        ipso (modus aequans &q, (Identity.reflexivity &s)).
      * match &b with | | end; simpl compare in |- *; quod idem est.
      * simpl compare in |- *. quod idem est.
Qed.

(* Value.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (v : Value) (w : Value), compare v w = Comparison.transpose (compare w v).
Proof.
  intros v w.
  match &v with | a | s | b | end;
    match &w with | c | t | d | end;
    simpl compare, Comparison.transpose in |- *.
  - ipso (Rational.Fast.comparison.antisymmetry &a &c).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (Ascii.String.comparison.antisymmetry &s &t).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - match &b with | | end; match &d with | | end; quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
Qed.

End comparison. (* Value.comparison *)

(* Values are ordered by [compare]. *)
Instance Value_ordered
  : Ordered compare LessThan :=
  {| Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry  := comparison.antisymmetry |}.

End Value. (* Value *)

Abbreviation Value := Value.T.

#[export] Existing Instance Value.Value_comparable.

#[export] Existing Instance Value.Value_ordered.

Module Attribute. (* Attribute *)

(* An attribute of a query: the table alias of the relation that it comes
 * from, and a column of that relation, as [p.id] is the column [id] of the
 * relation that [FROM patient p] calls [p]. Every alias in this code is
 * such a table alias, the name that [FROM] binds to a relation; a column
 * alias, which [AS] gives to a column of the result, is not used. A
 * relation written in [FROM] without an alias has its own name as its
 * table alias. A pair of two texts, so that the equality and the order of
 * pairs in Principia serve it.
 *)
(* Attribute.T *)
Abbreviation T := (Product Ascii.String Ascii.String).

Abbreviation Attribute := T.

(* The table alias of the relation that an attribute comes from.
 * [a] is the attribute. Returns its table alias, the [p] of [p.id].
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

(* The same column under another table alias, as when a predicate written
 * for a relation is read at the table alias that a query gives that
 * relation.
 * [n] is the new table alias and [a] the attribute. Returns the attribute
 * with the column of [a] and the table alias [n].
 *)
(* Attribute.set_alias *)
(* [Ascii.String -> Attribute -> Attribute] *)
Definition set_alias := fun (n : Ascii.String) (a : Attribute) .
  Product.introduction n (column a).

(* A total order on attributes, so that a set of them can be kept sorted:
 * the order of pairs, over the order of texts. It means nothing beyond
 * that.
 * Applied to two attributes, returns how the first stands to the second.
 *)
(* Attribute.compare *)
(* [Attribute -> Attribute -> Comparison] *)
Definition compare := Product.compare Ascii.String.compare Ascii.String.compare.

(* The first of two attributes comes before the second in the order of
 * [compare].
 *)
(* Attribute.LessThan *)
(* [Attribute -> Attribute -> Prop] *)
Definition LessThan := Product.LessThan Ascii.String.compare Ascii.String.compare.

(* Attributes are ordered by [compare], as pairs of ordered texts are. *)
Instance Attribute_ordered
  : Ordered compare LessThan :=
  Product.Product_ordered.

End Attribute. (* Attribute *)

Abbreviation Attribute := Attribute.T.

#[export] Existing Instance Attribute.Attribute_ordered.

Module Tuple. (* Tuple *)

(* A tuple of the model: a value for each of its attributes, as a row gives
 * a value for each column. A list of pairs, in the order in which an
 * expression produces the attributes, so that the order of lists and of
 * pairs in Principia orders tuples. Each attribute is named with the alias
 * of its relation, so in a tuple of a query no attribute occurs twice.
 *)
(* Tuple.T *)
Abbreviation T := (List (Product Attribute Value)).

Abbreviation Tuple := T.

(* A total order on tuples, so that a tuple can key a sorted map: the order
 * of lists, over the order of pairs, over the orders of attributes and of
 * values. It means nothing beyond that.
 * Applied to two tuples, returns how the first stands to the second.
 *)
(* Tuple.compare *)
(* [Tuple -> Tuple -> Comparison] *)
Definition compare := List.compare (Product.compare Attribute.compare Value.compare).

(* The first of two tuples comes before the second in the order of
 * [compare].
 *)
(* Tuple.LessThan *)
(* [Tuple -> Tuple -> Prop] *)
Definition LessThan := List.LessThan (Product.compare Attribute.compare Value.compare).

(* Tuples are ordered by [compare], as lists of ordered pairs are. *)
Instance Tuple_ordered
  : Ordered compare LessThan :=
  List.List_ordered.

(* The value that a tuple gives an attribute.
 * [a] is the attribute and [t] the tuple. Returns the value of the first
 * pair of [t] whose attribute is [a], or [None] when [t] gives [a] no value.
 *)
(* Tuple.find *)
(* [Attribute -> Tuple -> Option Value] *)
Definition find := fun (a : Attribute) (t : Tuple) .
  Option.map
    (fun (q : Product Attribute Value) . Product.second q)
    (List.head
      (List.filter (fun (q : Product Attribute Value) . Comparable.equal_to (Product.first q) a) t)).

(* The same tuple with every attribute under one alias, as when a scan reads
 * a record of a relation under the alias that a query gives it.
 * [n] is the alias and [t] the tuple. Returns [t] with each attribute's
 * alias set to [n] and every value kept.
 *)
(* Tuple.set_alias *)
(* [Ascii.String -> Tuple -> Tuple] *)
Definition set_alias := fun (n : Ascii.String) (t : Tuple) .
  List.map
    (fun (q : Product Attribute Value) .
      Product.introduction (Attribute.set_alias n (Product.first q)) (Product.second q))
    t.

(* The part of a tuple on some attributes, as [SELECT] keeps some columns of
 * a row. An attribute that the tuple does not give is given as [Null], as
 * every attribute that a tuple lacks is read, so that a tuple of a left
 * join with no partner groups with the tuples whose value there is [NULL].
 * [b] is the attributes kept and [t] the tuple. Returns a pair for each
 * attribute of [b], in the order of [b], with its value in [t].
 *)
(* Tuple.project *)
(* [List Attribute -> Tuple -> Tuple] *)
Definition project := fun (b : List Attribute) (t : Tuple) .
  List.map
    (fun (x : Attribute) .
      Product.introduction x
        match find x t with
        | Some v => v
        | None   => Value.Null
        end)
    b.

(* Every attribute of a tuple is under one alias, as every attribute of a
 * record stored under the name of its relation is under that name.
 * [r] is the alias and [t] the tuple. Holds when each pair of [t] has an
 * attribute whose alias is [r].
 *)
(* Tuple.Aliased *)
(* [Ascii.String -> Tuple -> Prop] *)
Fixpoint Aliased (r : Ascii.String) (t : Tuple) : Prop :=
  match t with
  | List.Nil       => Verum
  | List.Cons q t' => Attribute.alias (Product.first q) = r /\ Aliased r t'
  end.

(* Every attribute of a tuple is under one of a set of aliases, as every
 * attribute of a tuple of a query is under the alias of a relation that
 * the query reads.
 * [s] is the set of aliases and [t] the tuple. Holds when each pair of [t]
 * has an attribute whose alias is in [s].
 *)
(* Tuple.Covered *)
(* [Menge.Sorted Ascii.String.compare -> Tuple -> Prop] *)
Fixpoint Covered (s : Menge.Sorted Ascii.String.compare) (t : Tuple) : Prop :=
  match t with
  | List.Nil       => Verum
  | List.Cons q t' =>
      Menge.Sorted.test.member (Attribute.alias (Product.first q)) s = true /\ Covered s t'
  end.

Module finding. (* Tuple.finding *)

(* Setting one alias on a tuple and on an attribute does not change the
 * value found, as long as the tuple and the attribute were under one alias
 * before. Without that, two attributes of different aliases and the same
 * column would become one, and the first of them would be found.
 *)
(* Tuple.finding.renaming *)
Theorem renaming
  : forall (r : Ascii.String) (n : Ascii.String) (x : Attribute) (t : Tuple),
      Attribute.alias x = r -> Aliased r t ->
      find (Attribute.set_alias n x) (set_alias n t) = find x t.
Proof.
  intros r n x t hx.
  match &x with | xa xc end.
  simpl Attribute.alias in &hx.
  simpl in &hx.
  match &t with | | q (t' by IH) end per List.induction.
  - intro h.
    simpl find, set_alias in |- *.
    simpl in |- *.
    quod idem est.
  - intro h.
    simpl in &h.
    match &h with | hq ht end.
    match &q with | y w end.
    match &y with | ya yc end.
    simpl in &hq.
    simpl find, set_alias in |- *.
    simpl in |- *.
    (* The test of equality as [simpl] leaves it in the goal, so that its
     * reflection can rewrite the goal as written. *)
    let proof reflection
      := (fun (p : Attribute) (q : Attribute) . Comparable.reflection p q).
    simpl in &reflection.
    match
      (Product.equal_to
        (Ordered.equal_to Ascii.String.compare, Ordered.equal_to Ascii.String.compare)%prod
        (ya, yc)%prod (xa, xc)%prod)
    with | | end |- e1.
    + let proof eq := (modus aequans (&reflection (ya, yc)%prod (xa, xc)%prod), &e1).
      leibniz
        (modus aequans
          (&reflection (Attribute.set_alias n (ya, yc)%prod) (Attribute.set_alias n (xa, xc)%prod)),
          (congru (Attribute.set_alias n), &eq))
        in |- *.
      simpl in |- *.
      quod idem est.
    + match
        (Product.equal_to
          (Ordered.equal_to Ascii.String.compare, Ordered.equal_to Ascii.String.compare)%prod
          (Attribute.set_alias n (ya, yc)%prod) (Attribute.set_alias n (xa, xc)%prod))
      with | | end |- e2.
      * let proof eq
          := (modus aequans
               (&reflection
                 (Attribute.set_alias n (ya, yc)%prod) (Attribute.set_alias n (xa, xc)%prod)),
               &e2).
        simpl Attribute.set_alias, Attribute.column in &eq.
        simpl in &eq.
        match (Product.introduction.injectivity &eq) with | _ ec end.
        lemma same : (ya, yc)%prod = (xa, xc)%prod.
        { leibniz &hq, &hx, &ec in |- *. quod idem est. }
        leibniz (modus aequans (&reflection (ya, yc)%prod (xa, xc)%prod), &same) in &e1.
        ex &e1 quodlibet.
      * ipso (modus ponens &IH, &ht).
Qed.

(* A projection keeps what the tuple gives each attribute it keeps: the
 * value, or [Null] where the tuple gives none, as [project] reads it.
 *)
(* Tuple.finding.projection *)
Theorem projection
  : forall (c : List Attribute) (x : Attribute) (t : Tuple),
      List.Contains x c ->
      find x (project c t) = Some (match find x t with | Some v => v | None => Value.Null end).
Proof.
  intros c x t.
  match &c with | | y (c' by IH) end per List.induction.
  - intro h.
    simpl in &h.
    ex &h quodlibet.
  - intro h.
    simpl find, project in |- *.
    simpl in |- *.
    let proof reflection
      := (fun (p : Attribute) (q : Attribute) . Comparable.reflection p q).
    simpl in &reflection.
    match
      (Product.equal_to
        (Ordered.equal_to Ascii.String.compare, Ordered.equal_to Ascii.String.compare)%prod
        &y &x)
    with | | end |- e1.
    + let proof eq := (modus aequans (&reflection &y &x), &e1).
      leibniz &eq in |- *.
      ipso (refl _).
    + simpl in &h.
      match &h with | ex | hc end.
      * leibniz &ex in &e1.
        leibniz (modus aequans (&reflection &y &y), (refl &y)) in &e1.
        ex &e1 quodlibet.
      * ipso (&IH &hc).
Qed.

(* A concatenation gives an attribute the value that its first part gives
 * it, and only where the first part gives none the value of its second
 * part: [find] reads the first pair of the attribute.
 *)
(* Tuple.finding.concatenation *)
Theorem concatenation
  : forall (x : Attribute) (t1 : Tuple) (t2 : Tuple),
      find x (t1 ++ t2)%list
      = match find x t1 with | Some v => Some v | None => find x t2 end.
Proof.
  intros x t1 t2.
  match &t1 with | | q (t' by IH) end per List.induction.
  - ipso (refl _).
  - match &q with | y z end.
    simpl find in |- *.
    simpl in |- *.
    match
      (Product.equal_to
        (Ordered.equal_to Ascii.String.compare, Ordered.equal_to Ascii.String.compare)%prod
        &y &x)
    with | | end |- e1.
    + ipso (refl _).
    + ipso &IH.
Qed.

(* A tuple whose attributes are all under aliases of a set gives no value
 * to an attribute under an alias outside the set: no pair of the tuple has
 * that attribute.
 *)
(* Tuple.finding.absence *)
Theorem absence
  : forall (s : Menge.Sorted Ascii.String.compare) (x : Attribute) (t : Tuple),
      Covered s t -> Menge.Sorted.test.member (Attribute.alias x) s = false ->
      find x t = None.
Proof.
  intros s x t.
  match &t with | | q (t' by IH) end per List.induction.
  - intros _ _.
    ipso (refl _).
  - intros hc hx.
    match &q with | y z end.
    simpl Covered in &hc.
    match &hc with | hy ht end.
    simpl find in |- *.
    simpl in |- *.
    let proof reflection
      := (fun (p : Attribute) (q : Attribute) . Comparable.reflection p q).
    simpl in &reflection.
    match
      (Product.equal_to
        (Ordered.equal_to Ascii.String.compare, Ordered.equal_to Ascii.String.compare)%prod
        &y &x)
    with | | end |- e1.
    + let proof eq := (modus aequans (&reflection &y &x), &e1).
      leibniz &eq in &hy.
      lemma hy' : Menge.Sorted.test.member (Attribute.alias &x) &s = true.
      { ipso &hy. }
      leibniz &hy' in &hx.
      ex &hx quodlibet.
    + ipso (&IH &ht &hx).
Qed.

(* A tuple of one pair gives the attribute of the pair its value. *)
(* Tuple.finding.singleton *)
Theorem singleton
  : forall (b : Attribute) (v : Value),
      find b (List.Cons (Product.introduction b v) List.Nil) = Some v.
Proof.
  intros b v.
  simpl find in |- *.
  simpl in |- *.
  let proof reflection
    := (fun (p : Attribute) (q : Attribute) . Comparable.reflection p q).
  simpl in &reflection.
  leibniz (modus aequans (&reflection &b &b), (refl &b)) in |- *.
  ipso (refl _).
Qed.

End finding. (* Tuple.finding *)

End Tuple. (* Tuple *)

Abbreviation Tuple := Tuple.T.

#[export] Existing Instance Tuple.Tuple_ordered.

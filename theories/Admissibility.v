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
From Clearwater Require Import Database.
From Clearwater Require Import Aggregation.
From Clearwater Require Import Noninterference.
From Clearwater Require Import Multiplicity.

Local Unset Elimination Schemes.

Local Open Scope principia_container_scope.

(* The check of a query: both properties at once, for a signature and a
 * grain, in one pass over the query. A query is admitted when nothing
 * stands in its way: every scan is guarded, the two sides of every join are
 * kept apart, the grain is an attribute of the body, and the grain with the
 * grouping attributes holds a key of the body, unless every aggregate is
 * [MIN] or [MAX].
 *)
Module Admissibility. (* Admissibility *)

Module Obstruction. (* Admissibility.Obstruction *)

(* What stands in the way of admitting a query. [Guard o]: the obstruction
 * [o] to the first property, a scan that is not guarded or a relation that
 * is not declared. [UnkeyedJoin b]: at a join, one side had a key inside
 * the grain and the grouping attributes and the join has none, because
 * [b], the attribute of the join on the other side, is not a key there; a
 * tuple of the grain can then meet several partners and be counted more
 * than once. [UnkeyedBody]: the grain and the grouping attributes hold no
 * key of the body, and no join is to blame, as over a relation that has no
 * key. [UnseparatedJoin a b]: the join on [a = b] does not keep its two
 * sides apart, which the rules for keys read it by. [AbsentGrain x]: the
 * grain [x] is not an attribute of the body. [UnaggregatedQuery]: the
 * query is not an aggregate, so it counts nothing.
 *)
(* Admissibility.Obstruction.T *)
Inductive T : Type :=
  | Guard             : Noninterference.Obstruction -> T
  | UnkeyedJoin       : Attribute -> T
  | UnkeyedBody       : T
  | UnseparatedJoin   : Attribute -> Attribute -> T
  | AbsentGrain       : Attribute -> T
  | UnaggregatedQuery : T.

Abbreviation Obstruction := T.

End Obstruction. (* Admissibility.Obstruction *)

Abbreviation Obstruction := Obstruction.T.

Module Profile. (* Admissibility.Profile *)

(* What the pass of the check knows of one expression once it has passed
 * it: its keys, as [Multiplicity.keys] gives them but with every key that
 * holds a smaller one left out; its table aliases, as
 * [Multiplicity.aliases]; its attributes, as [Multiplicity.attributes];
 * and the obstructions found in it so far.
 *)
(* Admissibility.Profile.T *)
Inductive T : Type :=
  | introduction
    : List (Menge.Sorted Attribute.compare) -> Menge.Sorted Ascii.String.compare ->
      Menge.Sorted Attribute.compare -> List Obstruction -> T.

Abbreviation Profile := T.

(* The keys of an expression.
 * [p] is its profile. Returns the keys, none holding another.
 *)
(* Admissibility.Profile.keys *)
(* [Profile -> List (Menge.Sorted Attribute.compare)] *)
Definition keys := fun (p : Profile) .
  match p with
  | introduction k _ _ _ => k
  end.

(* The table aliases of an expression.
 * [p] is its profile. Returns the set of the aliases.
 *)
(* Admissibility.Profile.aliases *)
(* [Profile -> Menge.Sorted Ascii.String.compare] *)
Definition aliases := fun (p : Profile) .
  match p with
  | introduction _ a _ _ => a
  end.

(* The attributes of an expression.
 * [p] is its profile. Returns the set of the attributes.
 *)
(* Admissibility.Profile.attributes *)
(* [Profile -> Menge.Sorted Attribute.compare] *)
Definition attributes := fun (p : Profile) .
  match p with
  | introduction _ _ x _ => x
  end.

(* The obstructions found in an expression.
 * [p] is its profile. Returns the obstructions, in the order of the
 * expression from the left.
 *)
(* Admissibility.Profile.obstructions *)
(* [Profile -> List Obstruction] *)
Definition obstructions := fun (p : Profile) .
  match p with
  | introduction _ _ _ o => o
  end.

End Profile. (* Admissibility.Profile *)

Abbreviation Profile := Profile.T.

(* The keys of a list that hold no smaller key of it. A set that holds a
 * key is a key too, so the smaller one says all that the larger says, and
 * leaving the larger out keeps the number of keys small where joins would
 * multiply it. A key listed twice stays twice.
 * [l] is the list of keys. Returns those of them that hold no other key of
 * [l] strictly, in the order of [l].
 *)
(* Admissibility.minimal_keys *)
(* [List (Menge.Sorted Attribute.compare) -> List (Menge.Sorted Attribute.compare)] *)
Definition minimal_keys := fun (l : List (Menge.Sorted Attribute.compare)) .
  List.filter
    (fun (k : Menge.Sorted Attribute.compare) .
       match List.filter
               (fun (k' : Menge.Sorted Attribute.compare) .
                  (Menge.Sorted.test.included k' k
                   && Bool.negate (Menge.Sorted.test.included k k'))%bool)
               l with
       | List.Nil      => true
       | List.Cons _ _ => false
       end)
    l.

Module test. (* Admissibility.test *)

(* Whether some key of a list lies inside a set of attributes, which is
 * then a key too.
 * [l] is the list of keys and [v] the set. Returns [true] when a key of
 * [l] is included in [v].
 *)
(* Admissibility.test.keyed *)
(* [List (Menge.Sorted Attribute.compare) -> Menge.Sorted Attribute.compare -> Bool] *)
Definition keyed
  := fun (l : List (Menge.Sorted Attribute.compare)) (v : Menge.Sorted Attribute.compare) .
  match List.filter (fun (k : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k v) l
  with
  | List.Nil      => false
  | List.Cons _ _ => true
  end.

End test. (* Admissibility.test *)

(* The obstruction of a join on [a = b] that does not keep its sides apart,
 * as [Multiplicity.test.separated] asks it of one join: no table alias on
 * both sides, [a] under none of the right side, [b] under none of the
 * left.
 * [a] and [b] are the attributes of the join, [q1] and [q2] the profiles
 * of its left and right side. Returns [UnseparatedJoin a b], or nothing
 * when the sides are kept apart.
 *)
(* Admissibility.separation *)
(* [Attribute -> Attribute -> Profile -> Profile -> List Obstruction] *)
Definition separation := fun (a : Attribute) (b : Attribute) (q1 : Profile) (q2 : Profile) .
  match (Menge.Sorted.test.included
           (Menge.Sorted.intersection (Profile.aliases q1) (Profile.aliases q2))
           (Menge.Sorted.empty Ascii.String.compare)
         && Bool.negate (Menge.Sorted.test.member (Attribute.alias a) (Profile.aliases q2))
         && Bool.negate (Menge.Sorted.test.member (Attribute.alias b) (Profile.aliases q1)))%bool
  with
  | true  => List.Nil
  | false => List.Cons (Obstruction.UnseparatedJoin a b) List.Nil
  end.

(* The note of a join on [a = b] that loses the key: where the join has no
 * key inside [u] but its left side had one, [b] is named, since [b] alone
 * is no key of the right side; where only the right side had one, [a].
 * [a] and [b] are the attributes of the join, [u] the grain with the
 * grouping attributes, [k1] and [k2] the keys of the sides and [k] those of
 * the join. Returns [UnkeyedJoin] of the attribute named, or nothing.
 *)
(* Admissibility.blame *)
(* [Attribute -> Attribute -> Menge.Sorted Attribute.compare ->
 *   List (Menge.Sorted Attribute.compare) -> List (Menge.Sorted Attribute.compare) ->
 *   List (Menge.Sorted Attribute.compare) -> List Obstruction]
 *)
Definition blame
  := fun (a : Attribute) (b : Attribute) (u : Menge.Sorted Attribute.compare)
      (k1 : List (Menge.Sorted Attribute.compare)) (k2 : List (Menge.Sorted Attribute.compare))
      (k : List (Menge.Sorted Attribute.compare)) .
  match test.keyed k u with
  | true  => List.Nil
  | false =>
      match test.keyed k1 u with
      | true  => List.Cons (Obstruction.UnkeyedJoin b) List.Nil
      | false =>
          match test.keyed k2 u with
          | true  => List.Cons (Obstruction.UnkeyedJoin a) List.Nil
          | false => List.Nil
          end
      end
  end.

(* The pass of the check: the profile of an expression, built from the
 * bottom up, each operator visited once. The keys follow the rules of
 * [Multiplicity.keys] over the keys of the parts, then keep the minimal
 * ones; whether some key lies inside a set is the same over either. A scan
 * and a filter right above a scan are judged by
 * [Noninterference.obstructions], which looks no deeper there. A join that
 * loses every key inside [u] while one of its sides had one is noted as an
 * [UnkeyedJoin]; whether that stands in the way is known only at the top,
 * since a key can come back higher up, so [check] decides. A semijoin keeps
 * its left side alone, and of its right side only the obstructions of the
 * first property, as [Multiplicity.test.separated] asks nothing of that
 * side.
 * [s] is the signature, [u] the grain with the grouping attributes, and [e]
 * the expression. Returns the profile of [e].
 *)
(* Admissibility.profile *)
(* [Signature -> Menge.Sorted Attribute.compare -> Expression -> Profile] *)
Fixpoint profile (s : Signature) (u : Menge.Sorted Attribute.compare) (e : Expression)
  {struct e} : Profile :=
  match e with
  | Expression.Scan r a =>
      Profile.introduction (Multiplicity.keys s e) (Multiplicity.aliases e)
        (Multiplicity.attributes s e)
        (List.map Obstruction.Guard (Noninterference.obstructions s e))
  | Expression.Filter _ e' =>
      let q := profile s u e' in
      Profile.introduction (Profile.keys q) (Profile.aliases q) (Profile.attributes q)
        (match e' with
         | Expression.Scan _ _ => List.map Obstruction.Guard (Noninterference.obstructions s e)
         | _                   => Profile.obstructions q
         end)
  | Expression.Join a b e1 e2 =>
      let q1 := profile s u e1 in
      let q2 := profile s u e2 in
      let keys1 := Profile.keys q1 in
      let keys2 := Profile.keys q2 in
      let k
        := minimal_keys
             ((match List.filter
                       (fun (key : Menge.Sorted Attribute.compare) .
                          Menge.Sorted.test.included key
                            (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                       keys2 with
               | List.Nil      => List.Nil
               | List.Cons _ _ => keys1
               end)
              ++ List.bind keys1
                   (fun (key1 : Menge.Sorted Attribute.compare) .
                      List.map
                        (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                        keys2)
              ++ (match List.filter
                          (fun (key : Menge.Sorted Attribute.compare) .
                             Menge.Sorted.test.included key
                               (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare)))
                          keys1 with
                  | List.Nil      => List.Nil
                  | List.Cons _ _ => keys2
                  end))%list in
      Profile.introduction k
        (Menge.Sorted.union (Profile.aliases q1) (Profile.aliases q2))
        (Menge.Sorted.union (Profile.attributes q1) (Profile.attributes q2))
        (Profile.obstructions q1 ++ Profile.obstructions q2 ++ separation a b q1 q2
         ++ blame a b u keys1 keys2 k)%list
  | Expression.Aggregate _ _ e' =>
      let q := profile s u e' in
      Profile.introduction (Multiplicity.keys s e) (Multiplicity.aliases e)
        (Multiplicity.attributes s e) (Profile.obstructions q)
  | Expression.Project c e' =>
      let q := profile s u e' in
      Profile.introduction
        (List.filter
          (fun (key : Menge.Sorted Attribute.compare) .
             Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare c))
          (Profile.keys q))
        (Multiplicity.aliases e) (Multiplicity.attributes s e) (Profile.obstructions q)
  | Expression.Distinct e' =>
      let q := profile s u e' in
      Profile.introduction
        (match e' with
         | Expression.Project c _ =>
             minimal_keys
               (List.Cons (Menge.Sorted.convert.from.list Attribute.compare c) (Profile.keys q))
         | _ => Profile.keys q
         end)
        (Profile.aliases q) (Profile.attributes q) (Profile.obstructions q)
  | Expression.SemiJoin _ _ e1 e2 =>
      let q1 := profile s u e1 in
      let q2 := profile s u e2 in
      Profile.introduction (Profile.keys q1) (Profile.aliases q1) (Profile.attributes q1)
        (Profile.obstructions q1
         ++ List.filter
              (fun (o : Obstruction) .
                 match o with
                 | Obstruction.Guard _ => true
                 | _                   => false
                 end)
              (Profile.obstructions q2))%list
  | Expression.LeftJoin a b e1 e2 =>
      (* A left join keeps no key of its right side alone; where only that
       * side had a key inside [u], [a] is named, the attribute of the join
       * on the left. *)
      let q1 := profile s u e1 in
      let q2 := profile s u e2 in
      let keys1 := Profile.keys q1 in
      let keys2 := Profile.keys q2 in
      let k
        := minimal_keys
             ((match List.filter
                       (fun (key : Menge.Sorted Attribute.compare) .
                          Menge.Sorted.test.included key
                            (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                       keys2 with
               | List.Nil      => List.Nil
               | List.Cons _ _ => keys1
               end)
              ++ List.bind keys1
                   (fun (key1 : Menge.Sorted Attribute.compare) .
                      List.map
                        (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                        keys2))%list in
      Profile.introduction k
        (Menge.Sorted.union (Profile.aliases q1) (Profile.aliases q2))
        (Menge.Sorted.union (Profile.attributes q1) (Profile.attributes q2))
        (Profile.obstructions q1 ++ Profile.obstructions q2 ++ separation a b q1 q2
         ++ blame a b u keys1 keys2 k)%list
  end.

(* The pass of [profile] with the number of operators it visits: the same
 * recursion, each case adding one for its operator to the numbers of its
 * parts. It is not run; [auditing.specification] reads from it that the
 * check visits every operator once.
 * [s] is the signature, [u] the grain with the grouping attributes, and [e]
 * the expression. Returns the profile of [e] and the number of operators
 * visited.
 *)
(* Admissibility.tally *)
(* [Signature -> Menge.Sorted Attribute.compare -> Expression -> Product Profile Nat0.Fast] *)
Fixpoint tally (s : Signature) (u : Menge.Sorted Attribute.compare) (e : Expression)
  {struct e} : Product Profile Nat0.Fast :=
  match e with
  | Expression.Scan r a =>
      Product.introduction
        (Profile.introduction (Multiplicity.keys s e) (Multiplicity.aliases e)
          (Multiplicity.attributes s e)
          (List.map Obstruction.Guard (Noninterference.obstructions s e)))
        (Nat0.Fast.Positive Nat.Fast.Unity)
  | Expression.Filter _ e' =>
      let t := tally s u e' in
      let q := Product.first t in
      Product.introduction
        (Profile.introduction (Profile.keys q) (Profile.aliases q) (Profile.attributes q)
          (match e' with
           | Expression.Scan _ _ => List.map Obstruction.Guard (Noninterference.obstructions s e)
           | _                   => Profile.obstructions q
           end))
        (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t))
  | Expression.Join a b e1 e2 =>
      let t1 := tally s u e1 in
      let t2 := tally s u e2 in
      let q1 := Product.first t1 in
      let q2 := Product.first t2 in
      let keys1 := Profile.keys q1 in
      let keys2 := Profile.keys q2 in
      let k
        := minimal_keys
             ((match List.filter
                       (fun (key : Menge.Sorted Attribute.compare) .
                          Menge.Sorted.test.included key
                            (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                       keys2 with
               | List.Nil      => List.Nil
               | List.Cons _ _ => keys1
               end)
              ++ List.bind keys1
                   (fun (key1 : Menge.Sorted Attribute.compare) .
                      List.map
                        (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                        keys2)
              ++ (match List.filter
                          (fun (key : Menge.Sorted Attribute.compare) .
                             Menge.Sorted.test.included key
                               (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare)))
                          keys1 with
                  | List.Nil      => List.Nil
                  | List.Cons _ _ => keys2
                  end))%list in
      Product.introduction
        (Profile.introduction k
          (Menge.Sorted.union (Profile.aliases q1) (Profile.aliases q2))
          (Menge.Sorted.union (Profile.attributes q1) (Profile.attributes q2))
          (Profile.obstructions q1 ++ Profile.obstructions q2 ++ separation a b q1 q2
           ++ blame a b u keys1 keys2 k)%list)
        (Nat0.Fast.add (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t1))
          (Product.second t2))
  | Expression.Aggregate _ _ e' =>
      let t := tally s u e' in
      let q := Product.first t in
      Product.introduction
        (Profile.introduction (Multiplicity.keys s e) (Multiplicity.aliases e)
          (Multiplicity.attributes s e) (Profile.obstructions q))
        (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t))
  | Expression.Project c e' =>
      let t := tally s u e' in
      let q := Product.first t in
      Product.introduction
        (Profile.introduction
          (List.filter
            (fun (key : Menge.Sorted Attribute.compare) .
               Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare c))
            (Profile.keys q))
          (Multiplicity.aliases e) (Multiplicity.attributes s e) (Profile.obstructions q))
        (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t))
  | Expression.Distinct e' =>
      let t := tally s u e' in
      let q := Product.first t in
      Product.introduction
        (Profile.introduction
          (match e' with
           | Expression.Project c _ =>
               minimal_keys
                 (List.Cons (Menge.Sorted.convert.from.list Attribute.compare c) (Profile.keys q))
           | _ => Profile.keys q
           end)
          (Profile.aliases q) (Profile.attributes q) (Profile.obstructions q))
        (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t))
  | Expression.SemiJoin _ _ e1 e2 =>
      let t1 := tally s u e1 in
      let t2 := tally s u e2 in
      let q1 := Product.first t1 in
      let q2 := Product.first t2 in
      Product.introduction
        (Profile.introduction (Profile.keys q1) (Profile.aliases q1) (Profile.attributes q1)
          (Profile.obstructions q1
           ++ List.filter
                (fun (o : Obstruction) .
                   match o with
                   | Obstruction.Guard _ => true
                   | _                   => false
                   end)
                (Profile.obstructions q2))%list)
        (Nat0.Fast.add (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t1))
          (Product.second t2))
  | Expression.LeftJoin a b e1 e2 =>
      let t1 := tally s u e1 in
      let t2 := tally s u e2 in
      let q1 := Product.first t1 in
      let q2 := Product.first t2 in
      let keys1 := Profile.keys q1 in
      let keys2 := Profile.keys q2 in
      let k
        := minimal_keys
             ((match List.filter
                       (fun (key : Menge.Sorted Attribute.compare) .
                          Menge.Sorted.test.included key
                            (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                       keys2 with
               | List.Nil      => List.Nil
               | List.Cons _ _ => keys1
               end)
              ++ List.bind keys1
                   (fun (key1 : Menge.Sorted Attribute.compare) .
                      List.map
                        (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                        keys2))%list in
      Product.introduction
        (Profile.introduction k
          (Menge.Sorted.union (Profile.aliases q1) (Profile.aliases q2))
          (Menge.Sorted.union (Profile.attributes q1) (Profile.attributes q2))
          (Profile.obstructions q1 ++ Profile.obstructions q2 ++ separation a b q1 q2
           ++ blame a b u keys1 keys2 k)%list)
        (Nat0.Fast.add (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t1))
          (Product.second t2))
  end.

(* The check of a query against a signature and a grain. Only an aggregate
 * is a query that counts. Its body is passed once. The grain must be an
 * attribute of the body. The obstructions of the pass stand, except the
 * joins that lost the key: those stand only when the body, at its top, has
 * no key inside the grain with the grouping attributes and some aggregate
 * is not [MIN] or [MAX]; and when no join is to blame then, the body is.
 * [s] is the signature, [x] the grain and [q] the query. Returns every
 * obstruction found, none when the query is admitted.
 *)
(* Admissibility.check *)
(* [Signature -> Attribute -> Expression -> List Obstruction] *)
Definition check := fun (s : Signature) (x : Attribute) (q : Expression) .
  match q with
  | Expression.Aggregate ks gs e =>
      let u := Menge.Sorted.convert.from.list Attribute.compare (List.Cons x ks) in
      let p := profile s u e in
      let counted
        := (test.keyed (Profile.keys p) u
            || (match List.filter
                        (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g))
                        gs with
                | List.Nil      => true
                | List.Cons _ _ => false
                end))%bool in
      let joins
        := List.filter
             (fun (o : Obstruction) .
                match o with
                | Obstruction.UnkeyedJoin _ => true
                | _                         => false
                end)
             (Profile.obstructions p) in
      ((match Menge.Sorted.test.member x (Profile.attributes p) with
        | true  => List.Nil
        | false => List.Cons (Obstruction.AbsentGrain x) List.Nil
        end)
       ++ List.filter
            (fun (o : Obstruction) .
               match o with
               | Obstruction.UnkeyedJoin _ => Bool.negate counted
               | _                         => true
               end)
            (Profile.obstructions p)
       ++ (match counted with
           | true  => List.Nil
           | false =>
               match joins with
               | List.Nil      => List.Cons Obstruction.UnkeyedBody List.Nil
               | List.Cons _ _ => List.Nil
               end
           end))%list
  | _ => List.Cons Obstruction.UnaggregatedQuery List.Nil
  end.

(* [check] with the number of operators it visits: the same steps over
 * [tally] in place of [profile], one more for the aggregate at the top; a
 * query that is no aggregate is decided at its top alone. It is not run;
 * [auditing.specification] reads from it.
 * [s] is the signature, [x] the grain and [q] the query. Returns what
 * [check] returns and the number of operators visited.
 *)
(* Admissibility.audit *)
(* [Signature -> Attribute -> Expression -> Product (List Obstruction) Nat0.Fast] *)
Definition audit := fun (s : Signature) (x : Attribute) (q : Expression) .
  match q with
  | Expression.Aggregate ks gs e =>
      let u := Menge.Sorted.convert.from.list Attribute.compare (List.Cons x ks) in
      let t := tally s u e in
      let p := Product.first t in
      let counted
        := (test.keyed (Profile.keys p) u
            || (match List.filter
                        (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g))
                        gs with
                | List.Nil      => true
                | List.Cons _ _ => false
                end))%bool in
      let joins
        := List.filter
             (fun (o : Obstruction) .
                match o with
                | Obstruction.UnkeyedJoin _ => true
                | _                         => false
                end)
             (Profile.obstructions p) in
      Product.introduction
        ((match Menge.Sorted.test.member x (Profile.attributes p) with
          | true  => List.Nil
          | false => List.Cons (Obstruction.AbsentGrain x) List.Nil
          end)
         ++ List.filter
              (fun (o : Obstruction) .
                 match o with
                 | Obstruction.UnkeyedJoin _ => Bool.negate counted
                 | _                         => true
                 end)
              (Profile.obstructions p)
         ++ (match counted with
             | true  => List.Nil
             | false =>
                 match joins with
                 | List.Nil      => List.Cons Obstruction.UnkeyedBody List.Nil
                 | List.Cons _ _ => List.Nil
                 end
             end))%list
        (Nat0.Fast.add (Nat0.Fast.Positive Nat.Fast.Unity) (Product.second t))
  | _ =>
      Product.introduction (List.Cons Obstruction.UnaggregatedQuery List.Nil)
        (Nat0.Fast.Positive Nat.Fast.Unity)
  end.

(* The rules, which [check] decides: a query is admissible for a signature
 * and a grain when it is an aggregate whose body has the grain among its
 * attributes, every scan guarded, the sides of every join apart, and the
 * grain with the grouping attributes unique in it, unless every aggregate
 * is [MIN] or [MAX].
 * [s] is the signature, [x] the grain and [q] the query. Holds when [q] is
 * admissible.
 *)
(* Admissibility.Admissible *)
(* [Signature -> Attribute -> Expression -> Prop] *)
Definition Admissible := fun (s : Signature) (x : Attribute) (q : Expression) .
  match q with
  | Expression.Aggregate ks gs e =>
      Menge.Sorted.test.member x (Multiplicity.attributes s e) = true
      /\ Noninterference.obstructions s e = List.Nil
      /\ Multiplicity.test.separated e = true
      /\ (Multiplicity.Unique s e (Menge.Sorted.convert.from.list Attribute.compare (List.Cons x ks))
          \/ (forall (g : Aggregator), gs contains_member g -> Aggregator.test.idempotent g = true))
  | _ => Falsum
  end.

Module keying. (* Admissibility.keying *)

(* [test.keyed] says whether some key of the list lies inside the set. *)
(* Admissibility.keying.reflection *)
Theorem reflection
  : forall (l : List (Menge.Sorted Attribute.compare)) (v : Menge.Sorted Attribute.compare),
      test.keyed l v = true
      <-> forsome (k : Menge.Sorted Attribute.compare),
            l contains_member k /\ Menge.Sorted.test.included k v = true.
Proof.
  intros l v.
  divide et impera.
  - simpl test.keyed in |- *.
    match
      (List.filter (fun (k : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k &v) &l)
    with | | h t end |- e.
    + intro f.
      ex &f quodlibet.
    + intro hz.
      lemma hm
        : List.filter (fun (k : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k &v) &l
          contains_member &h.
      { leibniz &e in |- *.
        ipso (disjoin (refl &h), _). }
      let proof hm' := List.filtering.forward.specification &hm.
      exists &h.
      ipso &hm'.
  - intro w.
    match &w with | k c end.
    lemma hf
      : List.filter (fun (k0 : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k0 &v) &l
        contains_member &k.
    { ipso (List.filtering.backward.specification &c). }
    simpl test.keyed in |- *.
    match
      (List.filter (fun (k0 : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k0 &v) &l)
    with | | h t end |- e.
    + simpl in &hf.
      ex &hf quodlibet.
    + ipso (refl _).
Qed.

End keying. (* Admissibility.keying *)

(* Every key of a list holds a key that [minimal_keys] keeps, so leaving
 * out the keys that hold a smaller one changes no answer to whether some
 * key lies inside a set. By induction over a list of candidates that holds
 * every key strictly below the one at hand: a candidate strictly below it
 * is taken instead, and one that is not is dropped.
 *)
(* Admissibility.minimality *)
Theorem minimality
  : forall (l : List (Menge.Sorted Attribute.compare)) (k : Menge.Sorted Attribute.compare),
      l contains_member k ->
      forsome (k' : Menge.Sorted Attribute.compare),
        minimal_keys l contains_member k' /\ Menge.Sorted.test.included k' k = true.
Proof.
  intros l.
  lemma emptiness
    : forall (m : List (Menge.Sorted Attribute.compare)),
        (forall (a : Menge.Sorted Attribute.compare), ~ (m contains_member a)) -> m = List.Nil.
  { intros m h.
    match &m with | | a m' end.
    - ipso (refl _).
    - ex (&h &a (disjoin (refl &a), _)) quodlibet. }
  lemma reflexivity
    : forall (k : Menge.Sorted Attribute.compare), Menge.Sorted.test.included k k = true.
  { intro k.
    modus aequans (Menge.Sorted.inclusion.reflection &k &k),
      (fun (x : Attribute) (h : Menge.Sorted.test.member x &k = true) . h) |- r.
    ipso &r. }
  lemma transitivity
    : forall (k1 : Menge.Sorted Attribute.compare) (k2 : Menge.Sorted Attribute.compare)
        (k3 : Menge.Sorted Attribute.compare),
        Menge.Sorted.test.included k1 k2 = true -> Menge.Sorted.test.included k2 k3 = true ->
        Menge.Sorted.test.included k1 k3 = true.
  { intros k1 k2 k3 h12 h23.
    modus aequans (Menge.Sorted.inclusion.reflection &k1 &k2), &h12 |- i12.
    modus aequans (Menge.Sorted.inclusion.reflection &k2 &k3), &h23 |- i23.
    modus aequans (Menge.Sorted.inclusion.reflection &k1 &k3),
      (fun (x : Attribute) (h : Menge.Sorted.test.member x &k1 = true) . &i23 x (&i12 x h)) |- r.
    ipso &r. }
  lemma general
    : forall (c : List (Menge.Sorted Attribute.compare)),
        (forall (y : Menge.Sorted Attribute.compare), c contains_member y -> &l contains_member y) ->
        forall (k : Menge.Sorted Attribute.compare),
          &l contains_member k ->
          (forall (x : Menge.Sorted Attribute.compare),
             List.filter
               (fun (k' : Menge.Sorted Attribute.compare) .
                  (Menge.Sorted.test.included k' k
                   && Bool.negate (Menge.Sorted.test.included k k'))%bool)
               &l contains_member x ->
             c contains_member x) ->
          forsome (k' : Menge.Sorted Attribute.compare),
            minimal_keys &l contains_member k' /\ Menge.Sorted.test.included k' k = true.
  { intro c.
    match &c with | | y (c' by IH) end per List.induction.
    - intros hc k hk hb.
      lemma none
        : List.filter
            (fun (k' : Menge.Sorted Attribute.compare) .
               (Menge.Sorted.test.included k' &k
                && Bool.negate (Menge.Sorted.test.included &k k'))%bool)
            &l
          = List.Nil.
      { ipso (&emptiness _ (fun (x : Menge.Sorted Attribute.compare) (hx : _) . &hb x hx)). }
      lemma kept : minimal_keys &l contains_member &k.
      { simpl minimal_keys in |- *.
        lemma pk
          : match
              List.filter
                (fun (k' : Menge.Sorted Attribute.compare) .
                   (Menge.Sorted.test.included k' &k
                    && Bool.negate (Menge.Sorted.test.included &k k'))%bool)
                &l
            with
            | List.Nil      => true
            | List.Cons _ _ => false
            end
            = true.
        { leibniz &none in |- *.
          ipso (refl _). }
        let proof both := (conjoin &hk, &pk).
        ipso (List.filtering.backward.specification &both). }
      exists &k.
      ipso (conjoin &kept, (&reflexivity &k)).
    - intros hc k hk hb.
      lemma hl'
        : forall (z : Menge.Sorted Attribute.compare), &c' contains_member z -> &l contains_member z.
      { intros z hz.
        ipso (&hc &z (disjoin _, &hz)). }
      match
        ((Menge.Sorted.test.included &y &k && Bool.negate (Menge.Sorted.test.included &k &y))%bool)
      with | | end |- ey.
      + (* [y] lies strictly below [k]: what lies strictly below [y] lies
         * strictly below [k] and is not [y], so the other candidates hold it. *)
        modus aequans
          (Bool.conjunction.truth.specification (Menge.Sorted.test.included &y &k)
            (Bool.negate (Menge.Sorted.test.included &k &y))),
          &ey |- ey'.
        match &ey' with | yk ky end.
        lemma hy : &l contains_member &y.
        { ipso (&hc &y (disjoin (refl &y), _)). }
        lemma hb'
          : forall (x : Menge.Sorted Attribute.compare),
              List.filter
                (fun (k' : Menge.Sorted Attribute.compare) .
                   (Menge.Sorted.test.included k' &y
                    && Bool.negate (Menge.Sorted.test.included &y k'))%bool)
                &l contains_member x ->
              &c' contains_member x.
        { intros x hx.
          let proof hx' := List.filtering.forward.specification &hx.
          match &hx' with | xl px end.
          modus aequans
            (Bool.conjunction.truth.specification (Menge.Sorted.test.included &x &y)
              (Bool.negate (Menge.Sorted.test.included &y &x))),
            &px |- px'.
          match &px' with | xy yx end.
          lemma xk : Menge.Sorted.test.included &x &k = true.
          { ipso (&transitivity &x &y &k &xy &yk). }
          lemma kx : Bool.negate (Menge.Sorted.test.included &k &x) = true.
          { match (Menge.Sorted.test.included &k &x) with | | end |- e.
            - lemma ky' : Menge.Sorted.test.included &k &y = true.
              { ipso (&transitivity &k &x &y &e &xy). }
              leibniz &ky' in &ky.
              simpl in &ky.
              ex &ky quodlibet.
            - ipso (refl _). }
          lemma inb
            : List.filter
                (fun (k' : Menge.Sorted Attribute.compare) .
                   (Menge.Sorted.test.included k' &k
                    && Bool.negate (Menge.Sorted.test.included &k k'))%bool)
                &l contains_member &x.
          { lemma px2
              : (Menge.Sorted.test.included &x &k
                 && Bool.negate (Menge.Sorted.test.included &k &x))%bool = true.
            { leibniz &xk, &kx in |- *.
              ipso (refl _). }
            let proof both := (conjoin &xl, &px2).
            ipso (List.filtering.backward.specification &both). }
          match (&hb &x &inb) with | ex | inc end.
          - leibniz &ex in &yx.
            leibniz (&reflexivity &y) in &yx.
            simpl in &yx.
            ex &yx quodlibet.
          - ipso &inc. }
        match (&IH &hl' &y &hy &hb') with | k' hk' end.
        match &hk' with | m i end.
        exists &k'.
        ipso (conjoin &m, (&transitivity &k' &y &k &i &yk)).
      + (* [y] does not lie strictly below [k], so it is no candidate for it. *)
        lemma hb'
          : forall (x : Menge.Sorted Attribute.compare),
              List.filter
                (fun (k' : Menge.Sorted Attribute.compare) .
                   (Menge.Sorted.test.included k' &k
                    && Bool.negate (Menge.Sorted.test.included &k k'))%bool)
                &l contains_member x ->
              &c' contains_member x.
        { intros x hx.
          match (&hb &x &hx) with | ex | inc end.
          - let proof hx' := List.filtering.forward.specification &hx.
            match &hx' with | _ px end.
            leibniz &ex in &px.
            leibniz &ey in &px.
            ex &px quodlibet.
          - ipso &inc. }
        ipso (&IH &hl' &k &hk &hb'). }
  intros k hk.
  lemma sub
    : forall (y : Menge.Sorted Attribute.compare),
        List.filter
          (fun (k' : Menge.Sorted Attribute.compare) .
             (Menge.Sorted.test.included k' &k
              && Bool.negate (Menge.Sorted.test.included &k k'))%bool)
          &l contains_member y ->
        &l contains_member y.
  { intros y h.
    let proof h' := List.filtering.forward.specification &h.
    match &h' with | m _ end.
    ipso &m. }
  ipso (&general _ &sub &k &hk (fun (x : Menge.Sorted Attribute.compare) (h : _) . h)).
Qed.

Module profiling. (* Admissibility.profiling *)

(* The attributes that the pass gives an expression are its attributes. *)
(* Admissibility.profiling.attributes *)
Theorem attributes
  : forall (s : Signature) (u : Menge.Sorted Attribute.compare) (e : Expression),
      Profile.attributes (profile s u e) = Multiplicity.attributes s e.
Proof.
  intros s u e.
  lemma uniting
    : forall (x1 : Menge.Sorted Attribute.compare) (x2 : Menge.Sorted Attribute.compare)
        (y1 : Menge.Sorted Attribute.compare) (y2 : Menge.Sorted Attribute.compare),
        x1 = y1 -> x2 = y2 -> Menge.Sorted.union x1 x2 = Menge.Sorted.union y1 y2.
  { intros x1 x2 y1 y2 e1 e2.
    leibniz &e1, &e2 in |- *.
    ipso (refl _). }
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project c (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - ipso (refl _).
  - ipso &IH.
  - ipso (&uniting _ _ _ _ &IH1 &IH2).
  - ipso (refl _).
  - ipso (refl _).
  - ipso &IH.
  - ipso &IH1.
  - ipso (&uniting _ _ _ _ &IH1 &IH2).
Qed.

(* The aliases that the pass gives an expression are its aliases. *)
(* Admissibility.profiling.aliases *)
Theorem aliases
  : forall (s : Signature) (u : Menge.Sorted Attribute.compare) (e : Expression),
      Profile.aliases (profile s u e) = Multiplicity.aliases e.
Proof.
  intros s u e.
  lemma uniting
    : forall (x1 : Menge.Sorted Ascii.String.compare) (x2 : Menge.Sorted Ascii.String.compare)
        (y1 : Menge.Sorted Ascii.String.compare) (y2 : Menge.Sorted Ascii.String.compare),
        x1 = y1 -> x2 = y2 -> Menge.Sorted.union x1 x2 = Menge.Sorted.union y1 y2.
  { intros x1 x2 y1 y2 e1 e2.
    leibniz &e1, &e2 in |- *.
    ipso (refl _). }
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project c (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - ipso (refl _).
  - ipso &IH.
  - ipso (&uniting _ _ _ _ &IH1 &IH2).
  - ipso (refl _).
  - ipso (refl _).
  - ipso &IH.
  - ipso &IH1.
  - ipso (&uniting _ _ _ _ &IH1 &IH2).
Qed.

(* Some key that the pass gives an expression lies inside a set exactly
 * when some key that [Multiplicity.keys] gives it does: the pass applies
 * the same rules to keys of the parts that answer alike, and
 * [minimal_keys] changes no answer by [minimality]. Each rule is turned
 * into the answers of its parts: a concatenation answers if a part does, a
 * rule that keeps a side when [b] alone is a key answers as that and the
 * side do, a union of keys of two sides answers if both sides do, and a
 * filter to the keys inside [c] answers as the keys do for [c] meeting the
 * set.
 *)
(* Admissibility.profiling.keys *)
Theorem keys
  : forall (s : Signature) (u : Menge.Sorted Attribute.compare) (e : Expression)
      (v : Menge.Sorted Attribute.compare),
      test.keyed (Profile.keys (profile s u e)) v = test.keyed (Multiplicity.keys s e) v.
Proof.
  intros s u e.
  lemma truth : forall (b1 : Bool) (b2 : Bool), (b1 = true <-> b2 = true) -> b1 = b2.
  { intros b1 b2 h.
    match &h with | f g end.
    match &b1 with | | end; match &b2 with | | end.
    - ipso (refl _).
    - ex (&f (refl true)) quodlibet.
    - ipso (&g (refl true)).
    - ipso (refl _). }
  lemma transitivity
    : forall (k1 : Menge.Sorted Attribute.compare) (k2 : Menge.Sorted Attribute.compare)
        (k3 : Menge.Sorted Attribute.compare),
        Menge.Sorted.test.included k1 k2 = true -> Menge.Sorted.test.included k2 k3 = true ->
        Menge.Sorted.test.included k1 k3 = true.
  { intros k1 k2 k3 h12 h23.
    modus aequans (Menge.Sorted.inclusion.reflection &k1 &k2), &h12 |- i12.
    modus aequans (Menge.Sorted.inclusion.reflection &k2 &k3), &h23 |- i23.
    modus aequans (Menge.Sorted.inclusion.reflection &k1 &k3),
      (fun (x : Attribute) (h : Menge.Sorted.test.member x &k1 = true) . &i23 x (&i12 x h)) |- r.
    ipso &r. }
  lemma appending
    : forall (l1 : List (Menge.Sorted Attribute.compare)) (l2 : List (Menge.Sorted Attribute.compare))
        (v : Menge.Sorted Attribute.compare),
        test.keyed (l1 ++ l2)%list v = (test.keyed l1 v || test.keyed l2 v)%bool.
  { intros l1 l2 v.
    simpl test.keyed in |- *.
    leibniz
      (List.filtering.distributivity.over.concatenation
        (fun (k : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k &v) &l1 &l2)
      in |- *.
    match
      (List.filter (fun (k : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k &v) &l1)
    with | | h t end.
    - ipso (refl _).
    - ipso (refl _). }
  lemma minimizing
    : forall (l : List (Menge.Sorted Attribute.compare)) (v : Menge.Sorted Attribute.compare),
        test.keyed (minimal_keys l) v = test.keyed l v.
  { intros l v.
    lemma both : test.keyed (minimal_keys &l) &v = true <-> test.keyed &l &v = true.
    { divide et impera.
      - intro h.
        modus aequans (keying.reflection (minimal_keys &l) &v), &h |- w.
        match &w with | k c end.
        match &c with | m i end.
        let proof m' := List.filtering.forward.specification &m.
        match &m' with | m'' _ end.
        lemma w'
          : forsome (k0 : Menge.Sorted Attribute.compare),
              &l contains_member k0 /\ Menge.Sorted.test.included k0 &v = true.
        { exists &k.
          ipso (conjoin &m'', &i). }
        modus aequans (keying.reflection &l &v), &w' |- r.
        ipso &r.
      - intro h.
        modus aequans (keying.reflection &l &v), &h |- w.
        match &w with | k c end.
        match &c with | m i end.
        match (minimality &l &k &m) with | k' c' end.
        match &c' with | m' i' end.
        lemma w'
          : forsome (k0 : Menge.Sorted Attribute.compare),
              minimal_keys &l contains_member k0 /\ Menge.Sorted.test.included k0 &v = true.
        { exists &k'.
          ipso (conjoin &m', (&transitivity &k' &k &v &i' &i)). }
        modus aequans (keying.reflection (minimal_keys &l) &v), &w' |- r.
        ipso &r. }
    ipso (&truth _ _ &both). }
  lemma conditioning
    : forall (x : List (Menge.Sorted Attribute.compare)) (y : List (Menge.Sorted Attribute.compare))
        (w : Menge.Sorted Attribute.compare) (v : Menge.Sorted Attribute.compare),
        test.keyed
          (match List.filter
                   (fun (key : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included key w) x
           with
           | List.Nil      => List.Nil
           | List.Cons _ _ => y
           end)
          v
        = (test.keyed x w && test.keyed y v)%bool.
  { intros x y w v.
    simpl test.keyed in |- *.
    match
      (List.filter (fun (key : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included key &w) &x)
    with | | h t end.
    - ipso (refl _).
    - ipso (refl _). }
  lemma consing
    : forall (c : Menge.Sorted Attribute.compare) (l : List (Menge.Sorted Attribute.compare))
        (v : Menge.Sorted Attribute.compare),
        test.keyed (List.Cons c l) v = (Menge.Sorted.test.included c v || test.keyed l v)%bool.
  { intros c l v.
    simpl test.keyed, List.filter in |- *.
    match (Menge.Sorted.test.included &c &v) with | | end.
    - ipso (refl _).
    - ipso (refl _). }
  lemma pairing
    : forall (x1 : List (Menge.Sorted Attribute.compare)) (x2 : List (Menge.Sorted Attribute.compare))
        (v : Menge.Sorted Attribute.compare),
        test.keyed
          (List.bind x1
            (fun (key1 : Menge.Sorted Attribute.compare) .
               List.map
                 (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2) x2))
          v
        = (test.keyed x1 v && test.keyed x2 v)%bool.
  { intros x1 x2 v.
    lemma both
      : test.keyed
          (List.bind &x1
            (fun (key1 : Menge.Sorted Attribute.compare) .
               List.map
                 (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2) &x2))
          &v = true
        <-> (test.keyed &x1 &v && test.keyed &x2 &v)%bool = true.
    { divide et impera.
      - intro h.
        modus aequans (keying.reflection _ &v), &h |- w.
        match &w with | k c end.
        match &c with | m i end.
        modus aequans (List.binding.membership _ _ &k), &m |- b.
        match &b with | k1 c1 end.
        match &c1 with | m1 mm end.
        modus aequans (List.mapping.membership.specification _ &k &x2), &mm |- b2.
        match &b2 with | k2 c2 end.
        match &c2 with | m2 ek end.
        leibniz &ek in &i.
        modus aequans (Menge.Sorted.inclusion.reflection _ _), &i |- ii.
        modus aequans (Menge.Sorted.union.supremum &k1 &k2 &v), &ii |- sup.
        match &sup with | i1 i2 end.
        modus aequans (Menge.Sorted.inclusion.reflection &k1 &v), &i1 |- j1.
        modus aequans (Menge.Sorted.inclusion.reflection &k2 &v), &i2 |- j2.
        lemma w1
          : forsome (k0 : Menge.Sorted Attribute.compare),
              &x1 contains_member k0 /\ Menge.Sorted.test.included k0 &v = true.
        { exists &k1.
          ipso (conjoin &m1, &j1). }
        lemma w2
          : forsome (k0 : Menge.Sorted Attribute.compare),
              &x2 contains_member k0 /\ Menge.Sorted.test.included k0 &v = true.
        { exists &k2.
          ipso (conjoin &m2, &j2). }
        modus aequans (keying.reflection &x1 &v), &w1 |- t1.
        modus aequans (keying.reflection &x2 &v), &w2 |- t2.
        leibniz &t1, &t2 in |- *.
        ipso (refl _).
      - intro h.
        modus aequans
          (Bool.conjunction.truth.specification (test.keyed &x1 &v) (test.keyed &x2 &v)),
          &h |- h'.
        match &h' with | t1 t2 end.
        modus aequans (keying.reflection &x1 &v), &t1 |- w1.
        modus aequans (keying.reflection &x2 &v), &t2 |- w2.
        match &w1 with | k1 c1 end.
        match &c1 with | m1 j1 end.
        match &w2 with | k2 c2 end.
        match &c2 with | m2 j2 end.
        modus aequans (Menge.Sorted.inclusion.reflection &k1 &v), &j1 |- i1.
        modus aequans (Menge.Sorted.inclusion.reflection &k2 &v), &j2 |- i2.
        modus aequans (Menge.Sorted.union.supremum &k1 &k2 &v), (conjoin &i1, &i2) |- ii.
        modus aequans (Menge.Sorted.inclusion.reflection (Menge.Sorted.union &k1 &k2) &v), &ii
          |- j.
        lemma mm
          : List.map (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union &k1 key2) &x2
            contains_member (Menge.Sorted.union &k1 &k2).
        { ipso (List.mapping.preservation.membership _ &k2 &x2 &m2). }
        lemma m
          : List.bind &x1
              (fun (key1 : Menge.Sorted Attribute.compare) .
                 List.map
                   (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                   &x2)
            contains_member (Menge.Sorted.union &k1 &k2).
        { lemma w0
            : forsome (k0 : Menge.Sorted Attribute.compare),
                &x1 contains_member k0
                /\ List.map
                     (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union k0 key2) &x2
                   contains_member (Menge.Sorted.union &k1 &k2).
          { exists &k1.
            ipso (conjoin &m1, &mm). }
          modus aequans (List.binding.membership _ _ _), &w0 |- r.
          ipso &r. }
        lemma w
          : forsome (k0 : Menge.Sorted Attribute.compare),
              List.bind &x1
                (fun (key1 : Menge.Sorted Attribute.compare) .
                   List.map
                     (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                     &x2)
              contains_member k0
              /\ Menge.Sorted.test.included k0 &v = true.
        { exists (Menge.Sorted.union &k1 &k2).
          ipso (conjoin &m, &j). }
        modus aequans (keying.reflection _ &v), &w |- r.
        ipso &r. }
    ipso (&truth _ _ &both). }
  lemma restricting
    : forall (l : List (Menge.Sorted Attribute.compare)) (c : Menge.Sorted Attribute.compare)
        (v : Menge.Sorted Attribute.compare),
        test.keyed
          (List.filter
            (fun (key : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included key c) l)
          v
        = test.keyed l (Menge.Sorted.intersection c v).
  { intros l c v.
    lemma both
      : test.keyed
          (List.filter
            (fun (key : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included key &c) &l)
          &v = true
        <-> test.keyed &l (Menge.Sorted.intersection &c &v) = true.
    { divide et impera.
      - intro h.
        modus aequans (keying.reflection _ &v), &h |- w.
        match &w with | k cc end.
        match &cc with | m i end.
        let proof m' := List.filtering.forward.specification &m.
        match &m' with | ml ic end.
        modus aequans (Menge.Sorted.inclusion.reflection &k &c), &ic |- jc.
        modus aequans (Menge.Sorted.inclusion.reflection &k &v), &i |- jv.
        modus aequans (Menge.Sorted.intersection.infimum &c &v &k), (conjoin &jc, &jv) |- ji.
        modus aequans (Menge.Sorted.inclusion.reflection &k (Menge.Sorted.intersection &c &v)), &ji
          |- j.
        lemma w'
          : forsome (k0 : Menge.Sorted Attribute.compare),
              &l contains_member k0
              /\ Menge.Sorted.test.included k0 (Menge.Sorted.intersection &c &v) = true.
        { exists &k.
          ipso (conjoin &ml, &j). }
        modus aequans (keying.reflection &l (Menge.Sorted.intersection &c &v)), &w' |- r.
        ipso &r.
      - intro h.
        modus aequans (keying.reflection &l (Menge.Sorted.intersection &c &v)), &h |- w.
        match &w with | k cc end.
        match &cc with | m i end.
        modus aequans (Menge.Sorted.inclusion.reflection &k (Menge.Sorted.intersection &c &v)), &i
          |- ji.
        modus aequans (Menge.Sorted.intersection.infimum &c &v &k), &ji |- inf.
        match &inf with | jc jv end.
        modus aequans (Menge.Sorted.inclusion.reflection &k &c), &jc |- ic.
        modus aequans (Menge.Sorted.inclusion.reflection &k &v), &jv |- iv.
        lemma m'
          : List.filter
              (fun (key : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included key &c) &l
            contains_member &k.
        { let proof both' := (conjoin &m, &ic).
          ipso (List.filtering.backward.specification &both'). }
        lemma w'
          : forsome (k0 : Menge.Sorted Attribute.compare),
              List.filter
                (fun (key : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included key &c) &l
              contains_member k0
              /\ Menge.Sorted.test.included k0 &v = true.
        { exists &k.
          ipso (conjoin &m', &iv). }
        modus aequans (keying.reflection _ &v), &w' |- r.
        ipso &r. }
    ipso (&truth _ _ &both). }
  (* The rules of a join and of a left join, turned into the answers of
   * their sides. *)
  lemma expansion
    : forall (a : Attribute) (b : Attribute) (x1 : List (Menge.Sorted Attribute.compare))
        (x2 : List (Menge.Sorted Attribute.compare)) (v : Menge.Sorted Attribute.compare),
        test.keyed
          ((match List.filter
                    (fun (key : Menge.Sorted Attribute.compare) .
                       Menge.Sorted.test.included key
                         (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                    x2 with
            | List.Nil      => List.Nil
            | List.Cons _ _ => x1
            end)
           ++ List.bind x1
                (fun (key1 : Menge.Sorted Attribute.compare) .
                   List.map
                     (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                     x2)
           ++ (match List.filter
                       (fun (key : Menge.Sorted Attribute.compare) .
                          Menge.Sorted.test.included key
                            (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare)))
                       x1 with
               | List.Nil      => List.Nil
               | List.Cons _ _ => x2
               end))%list
          v
        = ((test.keyed x2 (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare))
            && test.keyed x1 v)
           || ((test.keyed x1 v && test.keyed x2 v)
               || (test.keyed x1 (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare))
                   && test.keyed x2 v)))%bool.
  { intros a b x1 x2 v.
    let c1
      := (match List.filter
                  (fun (key : Menge.Sorted Attribute.compare) .
                     Menge.Sorted.test.included key
                       (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
                  &x2 with
          | List.Nil      => List.Nil
          | List.Cons _ _ => &x1
          end) in |- *.
    let c2
      := (List.bind &x1
            (fun (key1 : Menge.Sorted Attribute.compare) .
               List.map
                 (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                 &x2)) in |- *.
    let c3
      := (match List.filter
                  (fun (key : Menge.Sorted Attribute.compare) .
                     Menge.Sorted.test.included key
                       (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare)))
                  &x1 with
          | List.Nil      => List.Nil
          | List.Cons _ _ => &x2
          end) in |- *.
    leibniz (&appending &c1 (&c2 ++ &c3)%list &v), (&appending &c2 &c3 &v) in |- *.
    lemma e1
      : test.keyed &c1 &v
        = (test.keyed &x2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare))
           && test.keyed &x1 &v)%bool.
    { ipso
        (&conditioning &x2 &x1 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)) &v). }
    lemma e2 : test.keyed &c2 &v = (test.keyed &x1 &v && test.keyed &x2 &v)%bool.
    { ipso (&pairing &x1 &x2 &v). }
    lemma e3
      : test.keyed &c3 &v
        = (test.keyed &x1 (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare))
           && test.keyed &x2 &v)%bool.
    { ipso
        (&conditioning &x1 &x2 (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare)) &v). }
    leibniz &e1, &e2, &e3 in |- *.
    ipso (refl _). }
  lemma left_expansion
    : forall (b : Attribute) (x1 : List (Menge.Sorted Attribute.compare))
        (x2 : List (Menge.Sorted Attribute.compare)) (v : Menge.Sorted Attribute.compare),
        test.keyed
          ((match List.filter
                    (fun (key : Menge.Sorted Attribute.compare) .
                       Menge.Sorted.test.included key
                         (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                    x2 with
            | List.Nil      => List.Nil
            | List.Cons _ _ => x1
            end)
           ++ List.bind x1
                (fun (key1 : Menge.Sorted Attribute.compare) .
                   List.map
                     (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                     x2))%list
          v
        = ((test.keyed x2 (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare))
            && test.keyed x1 v)
           || (test.keyed x1 v && test.keyed x2 v))%bool.
  { intros b x1 x2 v.
    let c1
      := (match List.filter
                  (fun (key : Menge.Sorted Attribute.compare) .
                     Menge.Sorted.test.included key
                       (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
                  &x2 with
          | List.Nil      => List.Nil
          | List.Cons _ _ => &x1
          end) in |- *.
    let c2
      := (List.bind &x1
            (fun (key1 : Menge.Sorted Attribute.compare) .
               List.map
                 (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                 &x2)) in |- *.
    leibniz (&appending &c1 &c2 &v) in |- *.
    lemma e1
      : test.keyed &c1 &v
        = (test.keyed &x2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare))
           && test.keyed &x1 &v)%bool.
    { ipso
        (&conditioning &x2 &x1 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)) &v). }
    lemma e2 : test.keyed &c2 &v = (test.keyed &x1 &v && test.keyed &x2 &v)%bool.
    { ipso (&pairing &x1 &x2 &v). }
    leibniz &e1, &e2 in |- *.
    ipso (refl _). }
  lemma joined
    : forall (a : Attribute) (b : Attribute)
        (p1 : List (Menge.Sorted Attribute.compare)) (p2 : List (Menge.Sorted Attribute.compare))
        (k1 : List (Menge.Sorted Attribute.compare)) (k2 : List (Menge.Sorted Attribute.compare))
        (v : Menge.Sorted Attribute.compare),
        (forall (w : Menge.Sorted Attribute.compare), test.keyed p1 w = test.keyed k1 w) ->
        (forall (w : Menge.Sorted Attribute.compare), test.keyed p2 w = test.keyed k2 w) ->
        test.keyed
          (minimal_keys
            ((match List.filter
                      (fun (key : Menge.Sorted Attribute.compare) .
                         Menge.Sorted.test.included key
                           (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                      p2 with
              | List.Nil      => List.Nil
              | List.Cons _ _ => p1
              end)
             ++ List.bind p1
                  (fun (key1 : Menge.Sorted Attribute.compare) .
                     List.map
                       (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                       p2)
             ++ (match List.filter
                         (fun (key : Menge.Sorted Attribute.compare) .
                            Menge.Sorted.test.included key
                              (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare)))
                         p1 with
                 | List.Nil      => List.Nil
                 | List.Cons _ _ => p2
                 end))%list)
          v
        = test.keyed
            ((match List.filter
                      (fun (key : Menge.Sorted Attribute.compare) .
                         Menge.Sorted.test.included key
                           (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                      k2 with
              | List.Nil      => List.Nil
              | List.Cons _ _ => k1
              end)
             ++ List.bind k1
                  (fun (key1 : Menge.Sorted Attribute.compare) .
                     List.map
                       (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                       k2)
             ++ (match List.filter
                         (fun (key : Menge.Sorted Attribute.compare) .
                            Menge.Sorted.test.included key
                              (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare)))
                         k1 with
                 | List.Nil      => List.Nil
                 | List.Cons _ _ => k2
                 end))%list
            v.
  { intros a b p1 p2 k1 k2 v h1 h2.
    lemma mid
      : ((test.keyed &p2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare))
          && test.keyed &p1 &v)
         || ((test.keyed &p1 &v && test.keyed &p2 &v)
             || (test.keyed &p1 (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare))
                 && test.keyed &p2 &v)))%bool
        = ((test.keyed &k2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare))
            && test.keyed &k1 &v)
           || ((test.keyed &k1 &v && test.keyed &k2 &v)
               || (test.keyed &k1 (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare))
                   && test.keyed &k2 &v)))%bool.
    { leibniz
        (&h1 &v), (&h1 (Menge.Sorted.insert &a (Menge.Sorted.empty Attribute.compare))),
        (&h2 &v), (&h2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
        in |- *.
      ipso (refl _). }
    ipso
      (trans (&minimizing _ &v),
        (trans (&expansion &a &b &p1 &p2 &v), (trans &mid, (symm (&expansion &a &b &k1 &k2 &v))))). }
  lemma left_joined
    : forall (b : Attribute)
        (p1 : List (Menge.Sorted Attribute.compare)) (p2 : List (Menge.Sorted Attribute.compare))
        (k1 : List (Menge.Sorted Attribute.compare)) (k2 : List (Menge.Sorted Attribute.compare))
        (v : Menge.Sorted Attribute.compare),
        (forall (w : Menge.Sorted Attribute.compare), test.keyed p1 w = test.keyed k1 w) ->
        (forall (w : Menge.Sorted Attribute.compare), test.keyed p2 w = test.keyed k2 w) ->
        test.keyed
          (minimal_keys
            ((match List.filter
                      (fun (key : Menge.Sorted Attribute.compare) .
                         Menge.Sorted.test.included key
                           (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                      p2 with
              | List.Nil      => List.Nil
              | List.Cons _ _ => p1
              end)
             ++ List.bind p1
                  (fun (key1 : Menge.Sorted Attribute.compare) .
                     List.map
                       (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                       p2))%list)
          v
        = test.keyed
            ((match List.filter
                      (fun (key : Menge.Sorted Attribute.compare) .
                         Menge.Sorted.test.included key
                           (Menge.Sorted.insert b (Menge.Sorted.empty Attribute.compare)))
                      k2 with
              | List.Nil      => List.Nil
              | List.Cons _ _ => k1
              end)
             ++ List.bind k1
                  (fun (key1 : Menge.Sorted Attribute.compare) .
                     List.map
                       (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                       k2))%list
            v.
  { intros b p1 p2 k1 k2 v h1 h2.
    lemma mid
      : ((test.keyed &p2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare))
          && test.keyed &p1 &v)
         || (test.keyed &p1 &v && test.keyed &p2 &v))%bool
        = ((test.keyed &k2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare))
            && test.keyed &k1 &v)
           || (test.keyed &k1 &v && test.keyed &k2 &v))%bool.
    { leibniz
        (&h1 &v), (&h2 &v), (&h2 (Menge.Sorted.insert &b (Menge.Sorted.empty Attribute.compare)))
        in |- *.
      ipso (refl _). }
    ipso
      (trans (&minimizing _ &v),
        (trans (&left_expansion &b &p1 &p2 &v),
          (trans &mid, (symm (&left_expansion &b &k1 &k2 &v))))). }
  lemma projected
    : forall (c : List Attribute) (p : List (Menge.Sorted Attribute.compare))
        (k : List (Menge.Sorted Attribute.compare)) (v : Menge.Sorted Attribute.compare),
        (forall (w : Menge.Sorted Attribute.compare), test.keyed p w = test.keyed k w) ->
        test.keyed
          (List.filter
            (fun (key : Menge.Sorted Attribute.compare) .
               Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare c))
            p)
          v
        = test.keyed
            (List.filter
              (fun (key : Menge.Sorted Attribute.compare) .
                 Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare c))
              k)
            v.
  { intros c p k v h.
    leibniz
      (&restricting &p (Menge.Sorted.convert.from.list Attribute.compare &c) &v),
      (&restricting &k (Menge.Sorted.convert.from.list Attribute.compare &c) &v)
      in |- *.
    ipso (&h _). }
  lemma distinct
    : forall (c : Menge.Sorted Attribute.compare) (p : List (Menge.Sorted Attribute.compare))
        (k : List (Menge.Sorted Attribute.compare)) (v : Menge.Sorted Attribute.compare),
        (forall (w : Menge.Sorted Attribute.compare), test.keyed p w = test.keyed k w) ->
        test.keyed (minimal_keys (List.Cons c p)) v = test.keyed (List.Cons c k) v.
  { intros c p k v h.
    leibniz
      (&minimizing (List.Cons &c &p) &v), (&consing &c &p &v), (&consing &c &k &v), (&h &v)
      in |- *.
    ipso (refl _). }
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project c (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - intro v.
    ipso (refl _).
  - intro v.
    ipso (&IH &v).
  - intro v.
    ipso (&joined &a &b _ _ _ _ &v &IH1 &IH2).
  - intro v.
    ipso (refl _).
  - intro v.
    ipso (&projected &c _ _ &v &IH).
  - (* [Distinct] over a projection has the attributes projected onto as a
     * key as well; over anything else it has the keys of what it is over. *)
    match &e' with
    | r a
    | p e''
    | a b e1 e2
    | ks gs e''
    | c e''
    | e''
    | a b e1 e2
    | a b e1 e2
    end.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + intro v.
      ipso (&distinct (Menge.Sorted.convert.from.list Attribute.compare &c) _ _ &v &IH).
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
  - intro v.
    ipso (&IH1 &v).
  - intro v.
    ipso (&left_joined &b _ _ _ _ &v &IH1 &IH2).
Qed.

(* The obstructions that the pass finds in an expression, the notes of the
 * joins that lost the key left out, are none exactly when the expression
 * is guarded and keeps the sides of its joins apart. Written with [true]
 * for an empty list, so that the cases rewrite. A semijoin passes on the
 * obstructions of the first property of its right side, which are those
 * that [Noninterference.obstructions] finds there.
 *)
(* Admissibility.profiling.obstructions *)
Theorem obstructions
  : forall (s : Signature) (u : Menge.Sorted Attribute.compare) (e : Expression),
      match
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.UnkeyedJoin _ => false
             | _                         => true
             end)
          (Profile.obstructions (profile s u e))
      with
      | List.Nil      => true
      | List.Cons _ _ => false
      end
      = (match Noninterference.obstructions s e with
         | List.Nil      => true
         | List.Cons _ _ => false
         end
         && Multiplicity.test.separated e)%bool.
Proof.
  intros s u e.
  lemma guarding
    : forall (p : Obstruction -> Bool) (l : List Noninterference.Obstruction),
        (forall (n : Noninterference.Obstruction), p (Obstruction.Guard n) = true) ->
        List.filter p (List.map Obstruction.Guard l) = List.map Obstruction.Guard l.
  { intros p l h.
    match &l with | | n (l' by IH) end per List.induction.
    - ipso (refl _).
    - simpl in |- *.
      leibniz (&h &n), &IH in |- *.
      ipso (refl _). }
  lemma emptying
    : forall (A : Type) (x : List A) (y : List A),
        match (x ++ y)%list with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match x with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && match y with
              | List.Nil      => true
              | List.Cons _ _ => false
              end)%bool.
  { intros A x y.
    match &x with | | a x' end.
    - ipso (refl _).
    - ipso (refl _). }
  lemma selecting
    : forall (p : Obstruction -> Bool) (B : Bool) (x : Obstruction),
        p x = true ->
        List.filter p
          (match B with
           | true  => List.Nil
           | false => List.Cons x List.Nil
           end)
        = match B with
          | true  => List.Nil
          | false => List.Cons x List.Nil
          end.
  { intros p B x h.
    match &B with | | end.
    - ipso (refl _).
    - simpl in |- *.
      leibniz &h in |- *.
      ipso (refl _). }
  lemma dropping
    : forall (p : Obstruction -> Bool) (B : Bool) (x : Obstruction),
        p x = false ->
        List.filter p
          (match B with
           | true  => List.Nil
           | false => List.Cons x List.Nil
           end)
        = List.Nil.
  { intros p B x h.
    match &B with | | end.
    - ipso (refl _).
    - simpl in |- *.
      leibniz &h in |- *.
      ipso (refl _). }
  lemma blaming
    : forall (p : Obstruction -> Bool) (a : Attribute) (b : Attribute)
        (v : Menge.Sorted Attribute.compare) (k1 : List (Menge.Sorted Attribute.compare))
        (k2 : List (Menge.Sorted Attribute.compare)) (k : List (Menge.Sorted Attribute.compare)),
        (forall (y : Attribute), p (Obstruction.UnkeyedJoin y) = false) ->
        List.filter p (blame a b v k1 k2 k) = List.Nil.
  { intros p a b v k1 k2 k h.
    simpl blame in |- *.
    match (test.keyed &k &v) with | | end.
    - ipso (refl _).
    - match (test.keyed &k1 &v) with | | end.
      + simpl in |- *.
        leibniz (&h &b) in |- *.
        ipso (refl _).
      + match (test.keyed &k2 &v) with | | end.
        * simpl in |- *.
          leibniz (&h &a) in |- *.
          ipso (refl _).
        * ipso (refl _). }
  lemma separating
    : forall (a : Attribute) (b : Attribute) (q1 : Profile) (q2 : Profile),
        match separation a b q1 q2 with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (Menge.Sorted.test.included
             (Menge.Sorted.intersection (Profile.aliases q1) (Profile.aliases q2))
             (Menge.Sorted.empty Ascii.String.compare)
           && Bool.negate (Menge.Sorted.test.member (Attribute.alias a) (Profile.aliases q2))
           && Bool.negate (Menge.Sorted.test.member (Attribute.alias b) (Profile.aliases q1)))%bool.
  { intros a b q1 q2.
    simpl separation in |- *.
    match
      ((Menge.Sorted.test.included
          (Menge.Sorted.intersection (Profile.aliases &q1) (Profile.aliases &q2))
          (Menge.Sorted.empty Ascii.String.compare)
        && Bool.negate (Menge.Sorted.test.member (Attribute.alias &a) (Profile.aliases &q2))
        && Bool.negate (Menge.Sorted.test.member (Attribute.alias &b) (Profile.aliases &q1)))%bool)
    with | | end.
    - ipso (refl _).
    - ipso (refl _). }
  lemma joined_guards
    : forall (o1 : List Obstruction) (o2 : List Obstruction)
        (l1 : List Noninterference.Obstruction) (l2 : List Noninterference.Obstruction)
        (a : Attribute) (b : Attribute) (q1 : Profile) (q2 : Profile)
        (v : Menge.Sorted Attribute.compare) (k1 : List (Menge.Sorted Attribute.compare))
        (k2 : List (Menge.Sorted Attribute.compare)) (k : List (Menge.Sorted Attribute.compare)),
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          o1
        = List.map Obstruction.Guard l1 ->
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          o2
        = List.map Obstruction.Guard l2 ->
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          (o1 ++ o2 ++ separation a b q1 q2 ++ blame a b v k1 k2 k)%list
        = List.map Obstruction.Guard (l1 ++ l2)%list.
  { intros o1 o2 l1 l2 a b q1 q2 v k1 k2 k h1 h2.
    let g
      := (fun (o : Obstruction) .
            match o with
            | Obstruction.Guard _ => true
            | _                   => false
            end) in |- *.
    leibniz
      (List.filtering.distributivity.over.concatenation &g &o1
        (&o2 ++ separation &a &b &q1 &q2 ++ blame &a &b &v &k1 &k2 &k)%list),
      (List.filtering.distributivity.over.concatenation &g &o2
        (separation &a &b &q1 &q2 ++ blame &a &b &v &k1 &k2 &k)%list),
      (List.filtering.distributivity.over.concatenation &g (separation &a &b &q1 &q2)
        (blame &a &b &v &k1 &k2 &k))
      in |- *.
    lemma s0 : List.filter &g (separation &a &b &q1 &q2) = List.Nil.
    { ipso (&dropping &g _ (Obstruction.UnseparatedJoin &a &b) (refl _)). }
    lemma b0 : List.filter &g (blame &a &b &v &k1 &k2 &k) = List.Nil.
    { ipso (&blaming &g &a &b &v &k1 &k2 &k (fun (y : Attribute) . refl _)). }
    lemma h1' : List.filter &g &o1 = List.map Obstruction.Guard &l1.
    { ipso &h1. }
    lemma h2' : List.filter &g &o2 = List.map Obstruction.Guard &l2.
    { ipso &h2. }
    leibniz &h1', &h2', &s0, &b0 in |- *.
    leibniz (List.mapping.distributivity.over.concatenation Obstruction.Guard &l1 &l2) in |- *.
    leibniz
      (List.concatenation.left.identity (A := Obstruction) List.Nil),
      (List.concatenation.right.identity (List.map Obstruction.Guard &l2))
      in |- *.
    ipso (refl _). }
  lemma semijoined_guards
    : forall (o1 : List Obstruction) (o2 : List Obstruction)
        (l1 : List Noninterference.Obstruction) (l2 : List Noninterference.Obstruction),
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          o1
        = List.map Obstruction.Guard l1 ->
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          o2
        = List.map Obstruction.Guard l2 ->
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          (o1
           ++ List.filter
                (fun (o : Obstruction) .
                   match o with
                   | Obstruction.Guard _ => true
                   | _                   => false
                   end)
                o2)%list
        = List.map Obstruction.Guard (l1 ++ l2)%list.
  { intros o1 o2 l1 l2 h1 h2.
    let g
      := (fun (o : Obstruction) .
            match o with
            | Obstruction.Guard _ => true
            | _                   => false
            end) in |- *.
    lemma h1' : List.filter &g &o1 = List.map Obstruction.Guard &l1.
    { ipso &h1. }
    lemma h2' : List.filter &g &o2 = List.map Obstruction.Guard &l2.
    { ipso &h2. }
    leibniz (List.filtering.distributivity.over.concatenation &g &o1 (List.filter &g &o2)) in |- *.
    leibniz &h1', &h2' in |- *.
    lemma again : List.filter &g (List.map Obstruction.Guard &l2) = List.map Obstruction.Guard &l2.
    { ipso (&guarding &g &l2 (fun (n : Noninterference.Obstruction) . refl _)). }
    leibniz &again in |- *.
    leibniz (List.mapping.distributivity.over.concatenation Obstruction.Guard &l1 &l2) in |- *.
    ipso (refl _). }
  (* The obstructions of the first property among those of the pass are
   * those that [Noninterference.obstructions] finds. *)
  lemma guards
    : forall (e0 : Expression),
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          (Profile.obstructions (profile &s &u e0))
        = List.map Obstruction.Guard (Noninterference.obstructions &s e0).
  { intro e0.
    match &e0 with
    | Scan r a
    | Filter p (e' by IH)
    | Join a b (e1 by IH1) (e2 by IH2)
    | Aggregate ks gs (e' by IH)
    | Project c (e' by IH)
    | Distinct (e' by IH)
    | SemiJoin a b (e1 by IH1) (e2 by IH2)
    | LeftJoin a b (e1 by IH1) (e2 by IH2)
    end per Expression.induction.
    - ipso (&guarding _ _ (fun (n : Noninterference.Obstruction) . refl _)).
    - match &e' with
      | r a
      | p' e''
      | a b e1 e2
      | ks gs e''
      | c e''
      | e''
      | a b e1 e2
      | a b e1 e2
      end.
      + ipso (&guarding _ _ (fun (n : Noninterference.Obstruction) . refl _)).
      + ipso &IH.
      + ipso &IH.
      + ipso &IH.
      + ipso &IH.
      + ipso &IH.
      + ipso &IH.
      + ipso &IH.
    - ipso (&joined_guards _ _ _ _ &a &b _ _ &u _ _ _ &IH1 &IH2).
    - ipso &IH.
    - ipso &IH.
    - ipso &IH.
    - ipso (&semijoined_guards _ _ _ _ &IH1 &IH2).
    - ipso (&joined_guards _ _ _ _ &a &b _ _ &u _ _ _ &IH1 &IH2). }
  lemma regrouping
    : forall (x1 : Bool) (y1 : Bool) (x2 : Bool) (y2 : Bool) (z1 : Bool) (z2 : Bool) (z3 : Bool),
        ((x1 && y1) && ((x2 && y2) && (((z1 && z2) && z3) && true)))%bool
        = ((x1 && x2) && ((((y1 && y2) && z1) && z2) && z3))%bool.
  { intros x1 y1 x2 y2 z1 z2 z3.
    match &x1 with | | end; match &y1 with | | end; match &x2 with | | end;
      match &y2 with | | end; match &z1 with | | end; match &z2 with | | end;
      match &z3 with | | end; ipso (refl _). }
  lemma exchange
    : forall (x1 : Bool) (y1 : Bool) (x2 : Bool), ((x1 && y1) && x2)%bool = ((x1 && x2) && y1)%bool.
  { intros x1 y1 x2.
    match &x1 with | | end; match &y1 with | | end; match &x2 with | | end; ipso (refl _). }
  lemma mapped
    : forall (l : List Noninterference.Obstruction),
        match List.map Obstruction.Guard l with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = match l with
          | List.Nil      => true
          | List.Cons _ _ => false
          end.
  { intro l.
    match &l with | | n l' end.
    - ipso (refl _).
    - ipso (refl _). }
  lemma scanned
    : forall (l : List Noninterference.Obstruction),
        match
          List.filter
            (fun (o : Obstruction) .
               match o with
               | Obstruction.UnkeyedJoin _ => false
               | _                         => true
               end)
            (List.map Obstruction.Guard l)
        with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match l with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && true)%bool.
  { intro l.
    leibniz
      (&guarding
        (fun (o : Obstruction) .
           match o with
           | Obstruction.UnkeyedJoin _ => false
           | _                         => true
           end)
        &l (fun (n : Noninterference.Obstruction) . refl _))
      in |- *.
    match &l with | | n l' end.
    - ipso (refl _).
    - ipso (refl _). }
  lemma joined
    : forall (o1 : List Obstruction) (o2 : List Obstruction)
        (l1 : List Noninterference.Obstruction) (l2 : List Noninterference.Obstruction)
        (t1 : Bool) (t2 : Bool)
        (a : Attribute) (b : Attribute) (q1 : Profile) (q2 : Profile)
        (A1 : Menge.Sorted Ascii.String.compare) (A2 : Menge.Sorted Ascii.String.compare)
        (v : Menge.Sorted Attribute.compare) (k1 : List (Menge.Sorted Attribute.compare))
        (k2 : List (Menge.Sorted Attribute.compare)) (k : List (Menge.Sorted Attribute.compare)),
        Profile.aliases q1 = A1 ->
        Profile.aliases q2 = A2 ->
        match
          List.filter
            (fun (o : Obstruction) .
               match o with
               | Obstruction.UnkeyedJoin _ => false
               | _                         => true
               end)
            o1
        with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match l1 with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && t1)%bool ->
        match
          List.filter
            (fun (o : Obstruction) .
               match o with
               | Obstruction.UnkeyedJoin _ => false
               | _                         => true
               end)
            o2
        with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match l2 with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && t2)%bool ->
        match
          List.filter
            (fun (o : Obstruction) .
               match o with
               | Obstruction.UnkeyedJoin _ => false
               | _                         => true
               end)
            (o1 ++ o2 ++ separation a b q1 q2 ++ blame a b v k1 k2 k)%list
        with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match (l1 ++ l2)%list with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && (t1 && t2
               && Menge.Sorted.test.included (Menge.Sorted.intersection A1 A2)
                    (Menge.Sorted.empty Ascii.String.compare)
               && Bool.negate (Menge.Sorted.test.member (Attribute.alias a) A2)
               && Bool.negate (Menge.Sorted.test.member (Attribute.alias b) A1)))%bool.
  { intros o1 o2 l1 l2 t1 t2 a b q1 q2 A1 A2 v k1 k2 k ea1 ea2 h1 h2.
    let n
      := (fun (o : Obstruction) .
            match o with
            | Obstruction.UnkeyedJoin _ => false
            | _                         => true
            end) in |- *.
    lemma h1'
      : match List.filter &n &o1 with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match &l1 with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && &t1)%bool.
    { ipso &h1. }
    lemma h2'
      : match List.filter &n &o2 with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match &l2 with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && &t2)%bool.
    { ipso &h2. }
    leibniz
      (List.filtering.distributivity.over.concatenation &n &o1
        (&o2 ++ separation &a &b &q1 &q2 ++ blame &a &b &v &k1 &k2 &k)%list),
      (List.filtering.distributivity.over.concatenation &n &o2
        (separation &a &b &q1 &q2 ++ blame &a &b &v &k1 &k2 &k)%list),
      (List.filtering.distributivity.over.concatenation &n (separation &a &b &q1 &q2)
        (blame &a &b &v &k1 &k2 &k))
      in |- *.
    lemma s1 : List.filter &n (separation &a &b &q1 &q2) = separation &a &b &q1 &q2.
    { ipso (&selecting &n _ (Obstruction.UnseparatedJoin &a &b) (refl _)). }
    lemma b1 : List.filter &n (blame &a &b &v &k1 &k2 &k) = List.Nil.
    { ipso (&blaming &n &a &b &v &k1 &k2 &k (fun (y : Attribute) . refl _)). }
    leibniz &s1, &b1 in |- *.
    leibniz
      (&emptying _ (List.filter &n &o1)
        (List.filter &n &o2 ++ separation &a &b &q1 &q2 ++ List.Nil)%list),
      (&emptying _ (List.filter &n &o2) (separation &a &b &q1 &q2 ++ List.Nil)%list),
      (&emptying _ (separation &a &b &q1 &q2) List.Nil),
      &h1', &h2', (&separating &a &b &q1 &q2), &ea1, &ea2, (&emptying _ &l1 &l2)
      in |- *.
    ipso (&regrouping _ _ _ _ _ _ _). }
  lemma semijoined
    : forall (o1 : List Obstruction) (o2 : List Obstruction)
        (l1 : List Noninterference.Obstruction) (l2 : List Noninterference.Obstruction) (t1 : Bool),
        match
          List.filter
            (fun (o : Obstruction) .
               match o with
               | Obstruction.UnkeyedJoin _ => false
               | _                         => true
               end)
            o1
        with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match l1 with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && t1)%bool ->
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.Guard _ => true
             | _                   => false
             end)
          o2
        = List.map Obstruction.Guard l2 ->
        match
          List.filter
            (fun (o : Obstruction) .
               match o with
               | Obstruction.UnkeyedJoin _ => false
               | _                         => true
               end)
            (o1
             ++ List.filter
                  (fun (o : Obstruction) .
                     match o with
                     | Obstruction.Guard _ => true
                     | _                   => false
                     end)
                  o2)%list
        with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match (l1 ++ l2)%list with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && t1)%bool.
  { intros o1 o2 l1 l2 t1 h1 h2.
    let n
      := (fun (o : Obstruction) .
            match o with
            | Obstruction.UnkeyedJoin _ => false
            | _                         => true
            end) in |- *.
    let g
      := (fun (o : Obstruction) .
            match o with
            | Obstruction.Guard _ => true
            | _                   => false
            end) in |- *.
    lemma h1'
      : match List.filter &n &o1 with
        | List.Nil      => true
        | List.Cons _ _ => false
        end
        = (match &l1 with
           | List.Nil      => true
           | List.Cons _ _ => false
           end
           && &t1)%bool.
    { ipso &h1. }
    lemma h2' : List.filter &g &o2 = List.map Obstruction.Guard &l2.
    { ipso &h2. }
    leibniz (List.filtering.distributivity.over.concatenation &n &o1 (List.filter &g &o2)) in |- *.
    leibniz &h2' in |- *.
    lemma kept : List.filter &n (List.map Obstruction.Guard &l2) = List.map Obstruction.Guard &l2.
    { ipso (&guarding &n &l2 (fun (m : Noninterference.Obstruction) . refl _)). }
    leibniz &kept in |- *.
    leibniz
      (&emptying _ (List.filter &n &o1) (List.map Obstruction.Guard &l2)),
      &h1', (&mapped &l2), (&emptying _ &l1 &l2)
      in |- *.
    ipso (&exchange _ _ _). }
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project c (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - ipso (&scanned _).
  - (* A filter right above a scan is judged with the scan; anything else
     * passes on what is below it. *)
    match &e' with
    | r a
    | p' e''
    | a b e1 e2
    | ks gs e''
    | c e''
    | e''
    | a b e1 e2
    | a b e1 e2
    end.
    + ipso (&scanned _).
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
  - ipso
      (&joined _ _ _ _ _ _ &a &b _ _ _ _ &u _ _ _ (aliases &s &u &e1) (aliases &s &u &e2) &IH1 &IH2).
  - ipso &IH.
  - ipso &IH.
  - ipso &IH.
  - ipso (&semijoined _ _ _ _ _ &IH1 (&guards &e2)).
  - ipso
      (&joined _ _ _ _ _ _ &a &b _ _ _ _ &u _ _ _ (aliases &s &u &e1) (aliases &s &u &e2) &IH1 &IH2).
Qed.

End profiling. (* Admissibility.profiling *)

Module checking. (* Admissibility.checking *)

(* The check is the rules: it finds no obstruction in a query exactly when
 * the query is admissible. What decides is whether the grain with the
 * grouping attributes holds a key or every aggregate is [MIN] or [MAX].
 * Where so, the notes of the joins that lost the key are dropped and the
 * other obstructions are none exactly when the body is guarded and keeps
 * its sides apart ([profiling.obstructions]); where not, the notes stand,
 * or the body is named, so some obstruction is found.
 *)
(* Admissibility.checking.specification *)
Theorem specification
  : forall (s : Signature) (x : Attribute) (q : Expression),
      check s x q = List.Nil <-> Admissible s x q.
Proof.
  lemma vacancy
    : forall (A : Type) (l : List A),
        match l with
        | List.Nil      => true
        | List.Cons _ _ => false
        end = true
        <-> l = List.Nil.
  { intros A l.
    match &l with | | a l' end.
    - divide et impera.
      + intro h.
        ipso (refl _).
      + intro h.
        ipso (refl _).
    - divide et impera.
      + intro h.
        ex &h quodlibet.
      + intro h.
        ex &h quodlibet. }
  lemma splitting
    : forall (A : Type) (y1 : List A) (y2 : List A),
        (y1 ++ y2)%list = List.Nil -> y1 = List.Nil /\ y2 = List.Nil.
  { intros A y1 y2 h.
    match &y1 with | | a y1' end.
    - ipso (conjoin (refl _), &h).
    - simpl in &h.
      ex &h quodlibet. }
  lemma idempotence
    : forall (gs : List Aggregator),
        match
          List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) gs
        with
        | List.Nil      => true
        | List.Cons _ _ => false
        end = true
        <-> (forall (g : Aggregator), gs contains_member g -> Aggregator.test.idempotent g = true).
  { intro gs.
    divide et impera.
    - intros h g hg.
      match (Aggregator.test.idempotent &g) with | | end |- e.
      + ipso (refl _).
      + lemma t : Bool.negate (Aggregator.test.idempotent &g) = true.
        { leibniz &e in |- *.
          ipso (refl _). }
        let proof both := (conjoin &hg, &t).
        lemma m
          : List.filter (fun (g0 : Aggregator) . Bool.negate (Aggregator.test.idempotent g0)) &gs
            contains_member &g.
        { ipso (List.filtering.backward.specification &both). }
        match
          (List.filter (fun (g0 : Aggregator) . Bool.negate (Aggregator.test.idempotent g0)) &gs)
        with | | y ys end |- ef.
        * simpl in &m.
          ex &m quodlibet.
        * ex &h quodlibet.
    - intro h.
      lemma none
        : List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) &gs
          = List.Nil.
      { match
          (List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) &gs)
        with | | y ys end |- ef.
        + ipso (refl _).
        + lemma m
            : List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) &gs
              contains_member &y.
          { leibniz &ef in |- *.
            ipso (disjoin (refl &y), _). }
          let proof m' := List.filtering.forward.specification &m.
          match &m' with | my t end.
          leibniz (&h &y &my) in &t.
          simpl in &t.
          ex &t quodlibet. }
      leibniz &none in |- *.
      ipso (refl _). }
  (* What the check computes over an aggregate, as the cases need it:
   * where the grain with the grouping attributes holds a key or the
   * aggregates are [MIN] and [MAX], it finds nothing exactly when the
   * grain is an attribute and nothing but the notes of joins is found;
   * where not, it finds something. *)
  lemma extraction
    : forall (x : Attribute) (u : Menge.Sorted Attribute.compare) (p : Profile)
        (gs : List Aggregator),
        (test.keyed (Profile.keys p) u
         || match
              List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) gs
            with
            | List.Nil      => true
            | List.Cons _ _ => false
            end)%bool = true ->
        ((match Menge.Sorted.test.member x (Profile.attributes p) with
          | true  => List.Nil
          | false => List.Cons (Obstruction.AbsentGrain x) List.Nil
          end)
         ++ List.filter
              (fun (o : Obstruction) .
                 match o with
                 | Obstruction.UnkeyedJoin _ =>
                     Bool.negate
                       (test.keyed (Profile.keys p) u
                        || match
                             List.filter
                               (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g))
                               gs
                           with
                           | List.Nil      => true
                           | List.Cons _ _ => false
                           end)%bool
                 | _ => true
                 end)
              (Profile.obstructions p)
         ++ match
              (test.keyed (Profile.keys p) u
               || match
                    List.filter
                      (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) gs
                  with
                  | List.Nil      => true
                  | List.Cons _ _ => false
                  end)%bool
            with
            | true  => List.Nil
            | false =>
                match
                  List.filter
                    (fun (o : Obstruction) .
                       match o with
                       | Obstruction.UnkeyedJoin _ => true
                       | _                         => false
                       end)
                    (Profile.obstructions p)
                with
                | List.Nil      => List.Cons Obstruction.UnkeyedBody List.Nil
                | List.Cons _ _ => List.Nil
                end
            end)%list
        = List.Nil ->
        Menge.Sorted.test.member x (Profile.attributes p) = true
        /\ List.filter
             (fun (o : Obstruction) .
                match o with
                | Obstruction.UnkeyedJoin _ => false
                | _                         => true
                end)
             (Profile.obstructions p)
           = List.Nil.
  { intros x u p gs hc hb.
    leibniz &hc in &hb.
    let proof sp := &splitting _ _ _ &hb.
    match &sp with | ha hr end.
    let proof sp2 := &splitting _ _ _ &hr.
    match &sp2 with | hf hz end.
    match (Menge.Sorted.test.member &x (Profile.attributes &p)) with | | end.
    - ipso (conjoin (refl _), &hf).
    - ex &ha quodlibet. }
  lemma refusal
    : forall (x : Attribute) (u : Menge.Sorted Attribute.compare) (p : Profile)
        (gs : List Aggregator),
        (test.keyed (Profile.keys p) u
         || match
              List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) gs
            with
            | List.Nil      => true
            | List.Cons _ _ => false
            end)%bool = false ->
        ((match Menge.Sorted.test.member x (Profile.attributes p) with
          | true  => List.Nil
          | false => List.Cons (Obstruction.AbsentGrain x) List.Nil
          end)
         ++ List.filter
              (fun (o : Obstruction) .
                 match o with
                 | Obstruction.UnkeyedJoin _ =>
                     Bool.negate
                       (test.keyed (Profile.keys p) u
                        || match
                             List.filter
                               (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g))
                               gs
                           with
                           | List.Nil      => true
                           | List.Cons _ _ => false
                           end)%bool
                 | _ => true
                 end)
              (Profile.obstructions p)
         ++ match
              (test.keyed (Profile.keys p) u
               || match
                    List.filter
                      (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) gs
                  with
                  | List.Nil      => true
                  | List.Cons _ _ => false
                  end)%bool
            with
            | true  => List.Nil
            | false =>
                match
                  List.filter
                    (fun (o : Obstruction) .
                       match o with
                       | Obstruction.UnkeyedJoin _ => true
                       | _                         => false
                       end)
                    (Profile.obstructions p)
                with
                | List.Nil      => List.Cons Obstruction.UnkeyedBody List.Nil
                | List.Cons _ _ => List.Nil
                end
            end)%list
        = List.Nil ->
        Falsum.
  { intros x u p gs hc hb.
    leibniz &hc in &hb.
    let proof sp := &splitting _ _ _ &hb.
    match &sp with | ha hr end.
    let proof sp2 := &splitting _ _ _ &hr.
    match &sp2 with | hf hz end.
    match (Profile.obstructions &p) with | | o rest end.
    - simpl in &hz.
      ex &hz quodlibet.
    - match &o with | n | y | | a b | y | end; simpl in &hf; ex &hf quodlibet. }
  lemma acceptance
    : forall (x : Attribute) (u : Menge.Sorted Attribute.compare) (p : Profile)
        (gs : List Aggregator),
        Menge.Sorted.test.member x (Profile.attributes p) = true ->
        (test.keyed (Profile.keys p) u
         || match
              List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) gs
            with
            | List.Nil      => true
            | List.Cons _ _ => false
            end)%bool = true ->
        List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.UnkeyedJoin _ => false
             | _                         => true
             end)
          (Profile.obstructions p)
        = List.Nil ->
        ((match Menge.Sorted.test.member x (Profile.attributes p) with
          | true  => List.Nil
          | false => List.Cons (Obstruction.AbsentGrain x) List.Nil
          end)
         ++ List.filter
              (fun (o : Obstruction) .
                 match o with
                 | Obstruction.UnkeyedJoin _ =>
                     Bool.negate
                       (test.keyed (Profile.keys p) u
                        || match
                             List.filter
                               (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g))
                               gs
                           with
                           | List.Nil      => true
                           | List.Cons _ _ => false
                           end)%bool
                 | _ => true
                 end)
              (Profile.obstructions p)
         ++ match
              (test.keyed (Profile.keys p) u
               || match
                    List.filter
                      (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) gs
                  with
                  | List.Nil      => true
                  | List.Cons _ _ => false
                  end)%bool
            with
            | true  => List.Nil
            | false =>
                match
                  List.filter
                    (fun (o : Obstruction) .
                       match o with
                       | Obstruction.UnkeyedJoin _ => true
                       | _                         => false
                       end)
                    (Profile.obstructions p)
                with
                | List.Nil      => List.Cons Obstruction.UnkeyedBody List.Nil
                | List.Cons _ _ => List.Nil
                end
            end)%list
        = List.Nil.
  { intros x u p gs hm hc hn.
    leibniz &hm, &hc in |- *.
    lemma hn'
      : List.filter
          (fun (o : Obstruction) .
             match o with
             | Obstruction.UnkeyedJoin _ => Bool.negate true
             | _                         => true
             end)
          (Profile.obstructions &p)
        = List.Nil.
    { ipso &hn. }
    leibniz &hn' in |- *.
    ipso (refl _). }
  intros s x q.
  match &q with
  | r a
  | p e
  | a b e1 e2
  | ks gs e
  | c e
  | e
  | a b e1 e2
  | a b e1 e2
  end.
  - divide et impera.
    + intro h.
      simpl in &h.
      ex &h quodlibet.
    + intro h.
      simpl Admissible in &h.
      ex &h quodlibet.
  - divide et impera.
    + intro h.
      simpl in &h.
      ex &h quodlibet.
    + intro h.
      simpl Admissible in &h.
      ex &h quodlibet.
  - divide et impera.
    + intro h.
      simpl in &h.
      ex &h quodlibet.
    + intro h.
      simpl Admissible in &h.
      ex &h quodlibet.
  - (* The grain with the grouping attributes holds a key of the pass, or
     * every aggregate is [MIN] or [MAX], exactly when the third rule
     * holds. *)
    lemma counting
      : (test.keyed
           (Profile.keys
             (profile &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e))
           (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks))
         || match
              List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) &gs
            with
            | List.Nil      => true
            | List.Cons _ _ => false
            end)%bool = true
        <-> (Multiplicity.Unique &s &e
               (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks))
             \/ (forall (g : Aggregator),
                   &gs contains_member g -> Aggregator.test.idempotent g = true)).
    { leibniz
        (profiling.keys &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e
          (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)))
        in |- *.
      divide et impera.
      - intro h.
        match
          (test.keyed (Multiplicity.keys &s &e)
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)))
        with | | end |- ek.
        + modus aequans
            (keying.reflection (Multiplicity.keys &s &e)
              (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks))),
            &ek |- w.
          ipso (disjoin &w, _).
        + simpl in &h.
          modus aequans (&idempotence &gs), &h |- w.
          ipso (disjoin _, &w).
      - intro h.
        match &h with | k | i end.
        + modus aequans
            (keying.reflection (Multiplicity.keys &s &e)
              (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks))),
            &k |- ek.
          leibniz &ek in |- *.
          ipso (refl _).
        + modus aequans (&idempotence &gs), &i |- ei.
          leibniz &ei in |- *.
          match
            (test.keyed (Multiplicity.keys &s &e)
              (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)))
          with | | end.
          * ipso (refl _).
          * ipso (refl _). }
    divide et impera.
    + intro hb.
      match
        ((test.keyed
            (Profile.keys
              (profile &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e))
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks))
          || match
               List.filter (fun (g : Aggregator) . Bool.negate (Aggregator.test.idempotent g)) &gs
             with
             | List.Nil      => true
             | List.Cons _ _ => false
             end)%bool)
      with | | end |- ec.
      * let proof got
          := &extraction &x (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks))
               (profile &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e)
               &gs &ec &hb.
        match &got with | hm hf end.
        leibniz
          (profiling.attributes &s
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e)
          in &hm.
        lemma en
          : match
              List.filter
                (fun (o : Obstruction) .
                   match o with
                   | Obstruction.UnkeyedJoin _ => false
                   | _                         => true
                   end)
                (Profile.obstructions
                  (profile &s
                    (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e))
            with
            | List.Nil      => true
            | List.Cons _ _ => false
            end = true.
        { leibniz &hf in |- *.
          ipso (refl _). }
        leibniz
          (profiling.obstructions &s
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e)
          in &en.
        modus aequans
          (Bool.conjunction.truth.specification
            (match Noninterference.obstructions &s &e with
             | List.Nil      => true
             | List.Cons _ _ => false
             end)
            (Multiplicity.test.separated &e)),
          &en |- en'.
        match &en' with | eo ep end.
        modus aequans (&vacancy _ (Noninterference.obstructions &s &e)), &eo |- ho.
        modus aequans &counting, (refl true) |- hu.
        ipso (conjoin &hm, (conjoin &ho, (conjoin &ep, &hu))).
      * ex
          (&refusal &x (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks))
            (profile &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e)
            &gs &ec &hb)
          quodlibet.
    + intro ha.
      match &ha with | hm rest end.
      match &rest with | ho rest2 end.
      match &rest2 with | hp hu end.
      modus aequans &counting, &hu |- hc.
      lemma hm'
        : Menge.Sorted.test.member &x
            (Profile.attributes
              (profile &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e))
          = true.
      { leibniz
          (profiling.attributes &s
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e)
          in |- *.
        ipso &hm. }
      lemma en
        : match
            List.filter
              (fun (o : Obstruction) .
                 match o with
                 | Obstruction.UnkeyedJoin _ => false
                 | _                         => true
                 end)
              (Profile.obstructions
                (profile &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e))
          with
          | List.Nil      => true
          | List.Cons _ _ => false
          end = true.
      { leibniz
          (profiling.obstructions &s
            (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e),
          &ho, &hp
          in |- *.
        ipso (refl _). }
      modus aequans (&vacancy _ _), &en |- hn.
      ipso
        (&acceptance &x (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) _ &gs
          &hm' &hc &hn).
  - divide et impera.
    + intro h.
      simpl in &h.
      ex &h quodlibet.
    + intro h.
      simpl Admissible in &h.
      ex &h quodlibet.
  - divide et impera.
    + intro h.
      simpl in &h.
      ex &h quodlibet.
    + intro h.
      simpl Admissible in &h.
      ex &h quodlibet.
  - divide et impera.
    + intro h.
      simpl in &h.
      ex &h quodlibet.
    + intro h.
      simpl Admissible in &h.
      ex &h quodlibet.
  - divide et impera.
    + intro h.
      simpl in &h.
      ex &h quodlibet.
    + intro h.
      simpl Admissible in &h.
      ex &h quodlibet.
Qed.

End checking. (* Admissibility.checking *)

Module auditing. (* Admissibility.auditing *)

(* One pass: [audit] returns what [check] returns, and over an aggregate it
 * visits exactly as many operators as the query has, so [check] visits
 * each operator once. That [check] ends on every query needs no theorem:
 * every function here is total.
 *)
(* Admissibility.auditing.specification *)
Theorem specification
  : forall (s : Signature) (x : Attribute) (q : Expression),
      Product.first (audit s x q) = check s x q
      /\ (forall (ks : List Attribute) (gs : List Aggregator) (e : Expression),
            q = Expression.Aggregate ks gs e -> Product.second (audit s x q) = Expression.size q).
Proof.
  (* [tally] computes the profile of [profile] and counts the operators. *)
  lemma tallying
    : forall (s : Signature) (u : Menge.Sorted Attribute.compare) (e : Expression),
        Product.first (tally s u e) = profile s u e /\ Product.second (tally s u e) = Expression.size e.
  { intros s u e.
    match &e with
    | Scan r a
    | Filter p (e' by IH)
    | Join a b (e1 by IH1) (e2 by IH2)
    | Aggregate ks gs (e' by IH)
    | Project c (e' by IH)
    | Distinct (e' by IH)
    | SemiJoin a b (e1 by IH1) (e2 by IH2)
    | LeftJoin a b (e1 by IH1) (e2 by IH2)
    end per Expression.induction.
    - ipso (conjoin (refl _), (refl _)).
    - match &IH with | f n end.
      simpl in |- *.
      leibniz &f, &n in |- *.
      ipso (conjoin (refl _), (refl _)).
    - match &IH1 with | f1 n1 end.
      match &IH2 with | f2 n2 end.
      simpl in |- *.
      leibniz &f1, &n1, &f2, &n2 in |- *.
      ipso (conjoin (refl _), (refl _)).
    - match &IH with | f n end.
      simpl in |- *.
      leibniz &f, &n in |- *.
      ipso (conjoin (refl _), (refl _)).
    - match &IH with | f n end.
      simpl in |- *.
      leibniz &f, &n in |- *.
      ipso (conjoin (refl _), (refl _)).
    - match &IH with | f n end.
      simpl in |- *.
      leibniz &f, &n in |- *.
      ipso (conjoin (refl _), (refl _)).
    - match &IH1 with | f1 n1 end.
      match &IH2 with | f2 n2 end.
      simpl in |- *.
      leibniz &f1, &n1, &f2, &n2 in |- *.
      ipso (conjoin (refl _), (refl _)).
    - match &IH1 with | f1 n1 end.
      match &IH2 with | f2 n2 end.
      simpl in |- *.
      leibniz &f1, &n1, &f2, &n2 in |- *.
      ipso (conjoin (refl _), (refl _)). }
  intros s x q.
  match &q with
  | r a
  | p e
  | a b e1 e2
  | ks gs e
  | c e
  | e
  | a b e1 e2
  | a b e1 e2
  end.
  - divide et impera.
    + ipso (refl _).
    + intros ks gs e h.
      ex &h quodlibet.
  - divide et impera.
    + ipso (refl _).
    + intros ks gs e0 h.
      ex &h quodlibet.
  - divide et impera.
    + ipso (refl _).
    + intros ks gs e h.
      ex &h quodlibet.
  - match
      (&tallying &s (Menge.Sorted.convert.from.list Attribute.compare (List.Cons &x &ks)) &e)
    with | f n end.
    divide et impera.
    + simpl in |- *.
      leibniz &f in |- *.
      ipso (refl _).
    + intros ks' gs' e' h.
      simpl in |- *.
      leibniz &n in |- *.
      ipso (refl _).
  - divide et impera.
    + ipso (refl _).
    + intros ks gs e0 h.
      ex &h quodlibet.
  - divide et impera.
    + ipso (refl _).
    + intros ks gs e0 h.
      ex &h quodlibet.
  - divide et impera.
    + ipso (refl _).
    + intros ks gs e h.
      ex &h quodlibet.
  - divide et impera.
    + ipso (refl _).
    + intros ks gs e h.
      ex &h quodlibet.
Qed.

End auditing. (* Admissibility.auditing *)

(* What the check guarantees of a query it accepts, both properties at
 * once. Invalid records do not change the result: on two databases whose
 * valid parts coincide the query computes coinciding relations
 * ([Noninterference.counting]). And no key of the grain is counted twice
 * within a group: on a database that fits the signature, the grain with
 * the grouping attributes is a key of the body, or every aggregate is
 * [MIN] or [MAX] and the query computes over the body what it computes
 * over its [Distinct] ([Multiplicity.uniqueness]). Both follow from
 * [checking.specification].
 *)
(* Admissibility.soundness *)
Theorem soundness
  : forall (s : Signature) (x : Attribute) (ks : List Attribute) (gs : List Aggregator)
      (e : Expression),
      check s x (Expression.Aggregate ks gs e) = List.Nil ->
      (forall (d1 : Database Nat0.Fast) (d2 : Database Nat0.Fast),
         Signature.Aliased s ->
         Database.Aliased Nat0.Fast.Zero d1 -> Database.Aliased Nat0.Fast.Zero d2 ->
         Database.Coincident Nat0.Fast.Zero
           (Database.valid_part Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) s d1)
           (Database.valid_part Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) s d2) ->
         Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
           (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
             (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d1
             (Expression.Aggregate ks gs e))
           (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
             (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d2
             (Expression.Aggregate ks gs e)))
      /\ (forall (d : Database Nat0.Fast),
            Database.Fits Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) s d ->
            Database.Aliased Nat0.Fast.Zero d ->
            Database.Relation.Key Nat0.Fast.add Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity)
              (Menge.Sorted.convert.from.list Attribute.compare (List.Cons x ks))
              (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d e)
            \/ ((forall (g : Aggregator),
                   gs contains_member g -> Aggregator.test.idempotent g = true)
                /\ Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
                     (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                       (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d
                       (Expression.Aggregate ks gs e))
                     (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
                       (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d
                       (Expression.Aggregate ks gs (Expression.Distinct e))))).
Proof.
  intros s x ks gs e h.
  modus aequans (checking.specification &s &x (Expression.Aggregate &ks &gs &e)), &h |- a.
  match &a with | hm rest end.
  match &rest with | ho rest2 end.
  match &rest2 with | hp hu end.
  divide et impera.
  - intros d1 d2 hsa h1 h2 hv.
    ipso (Noninterference.counting &s &d1 &d2 (Expression.Aggregate &ks &gs &e) &hsa &h1 &h2 &ho &hv).
  - intros d hf ha.
    ipso (Multiplicity.uniqueness &s &d &ks &gs &e &x &hf &ha &hp &hu).
Qed.

End Admissibility. (* Admissibility *)

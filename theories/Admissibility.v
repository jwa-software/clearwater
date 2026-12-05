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
From Clearwater Require Import Multiplicity.

Local Unset Elimination Schemes.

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
 * [Multiplicity.aliases]; its attributes; and the obstructions found in
 * it so far.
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
  let inside
    := fun (l : List (Menge.Sorted Attribute.compare)) .
         match List.filter
                 (fun (k : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k u)
                 l with
         | List.Nil      => false
         | List.Cons _ _ => true
         end in
  let apart
    := fun (a : Attribute) (b : Attribute) (q1 : Profile) (q2 : Profile) .
         match (Menge.Sorted.test.included
                  (Menge.Sorted.intersection (Profile.aliases q1) (Profile.aliases q2))
                  (Menge.Sorted.empty Ascii.String.compare)
                && Bool.negate
                     (Menge.Sorted.test.member (Attribute.alias a) (Profile.aliases q2))
                && Bool.negate
                     (Menge.Sorted.test.member (Attribute.alias b) (Profile.aliases q1)))%bool
         with
         | true  => List.Nil
         | false => List.Cons (Obstruction.UnseparatedJoin a b) List.Nil
         end in
  let blamed
    := fun (a : Attribute) (b : Attribute) (k1 : List (Menge.Sorted Attribute.compare))
         (k2 : List (Menge.Sorted Attribute.compare)) (k : List (Menge.Sorted Attribute.compare)) .
         match inside k with
         | true  => List.Nil
         | false =>
             match inside k1 with
             | true  => List.Cons (Obstruction.UnkeyedJoin b) List.Nil
             | false =>
                 match inside k2 with
                 | true  => List.Cons (Obstruction.UnkeyedJoin a) List.Nil
                 | false => List.Nil
                 end
             end
         end in
  match e with
  | Expression.Scan r a =>
      Profile.introduction
        (Multiplicity.keys s e)
        (Multiplicity.aliases e)
        (match Signature.find r s with
         | None     => Menge.Sorted.empty Attribute.compare
         | Some rel =>
             Menge.Sorted.convert.from.list Attribute.compare
               (List.map (fun (c : Ascii.String) . Product.introduction a c)
                 (Signature.Relation.attributes rel))
         end)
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
        (Profile.obstructions q1 ++ Profile.obstructions q2 ++ apart a b q1 q2
         ++ blamed a b keys1 keys2 k)%list
  | Expression.Aggregate ks _ e' =>
      (* The values of the aggregators are named by position under the empty
       * alias; a grain names a tuple counted, never one of them, so they are
       * not counted among the attributes. *)
      let q := profile s u e' in
      Profile.introduction (Multiplicity.keys s e) (Multiplicity.aliases e)
        (Menge.Sorted.convert.from.list Attribute.compare ks) (Profile.obstructions q)
  | Expression.Project c e' =>
      let q := profile s u e' in
      Profile.introduction
        (List.filter
          (fun (key : Menge.Sorted Attribute.compare) .
             Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare c))
          (Profile.keys q))
        (Multiplicity.aliases e)
        (Menge.Sorted.convert.from.list Attribute.compare c)
        (Profile.obstructions q)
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
        (Profile.obstructions q1 ++ Profile.obstructions q2 ++ apart a b q1 q2
         ++ blamed a b keys1 keys2 k)%list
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
        := ((match List.filter
                     (fun (k : Menge.Sorted Attribute.compare) . Menge.Sorted.test.included k u)
                     (Profile.keys p) with
             | List.Nil      => false
             | List.Cons _ _ => true
             end)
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

End Admissibility. (* Admissibility *)

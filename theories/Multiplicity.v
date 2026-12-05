(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Signature.
From Clearwater Require Import Expression.

(* The second property: a query counts each key of its grain at most once
 * within a group. This file holds the keys that an expression keeps.
 *)
Module Multiplicity. (* Multiplicity *)

(* The keys of an expression, carried up from the key that the signature
 * gives each relation: sets of attributes on which the expression is meant
 * to hold each tuple at most once, on every database that fits the
 * signature. That it does is a law of its own; this is the rules alone.
 * A scan has the key of its relation, at the table alias of the scan. A
 * filter and a semijoin keep the keys of the side they keep tuples of,
 * since they only take tuples away. A projection keeps the keys that lie
 * inside the attributes it keeps. A join keeps the keys of its left side
 * when [b] alone is a key of its right side, since then a tuple on the left
 * meets at most one partner; the union of a key of each side; and the keys
 * of its right side when [a] alone is a key of its left side. A left join
 * has the first two and not the third: the tuples of its left side that
 * have no partner all read [Null] on the attributes of the right side.
 * [Distinct] keeps the keys of what it is over, since it only lowers
 * multiplicities, and over a projection onto [c] has [c] as well. An
 * aggregate has its grouping attributes, the empty set when there are
 * none, since its result is then one tuple. "[b] alone is a key" is read
 * as "some key lies inside the set of [b]", since a set that holds a key
 * is one too.
 * [s] is the signature and [e] the expression. Returns the keys of [e]; a
 * key may be listed more than once.
 *)
(* Multiplicity.keys *)
(* [Signature -> Expression -> List (Menge.Sorted Attribute.compare)] *)
Fixpoint keys (s : Signature) (e : Expression) {struct e}
  : List (Menge.Sorted Attribute.compare) :=
  match e with
  | Expression.Scan r a =>
      match Signature.find r s with
      | None     => List.Nil
      | Some rel =>
          match Signature.Relation.key rel with
          | None   => List.Nil
          | Some k =>
              List.Cons
                (Menge.Sorted.insert (Product.introduction a k)
                  (Menge.Sorted.empty Attribute.compare))
                List.Nil
          end
      end
  | Expression.Filter _ e' =>
      keys s e'
  | Expression.Join a b e1 e2 =>
      let keys1 := keys s e1 in
      let keys2 := keys s e2 in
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
               List.map (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                 keys2)
       ++ (match List.filter
                   (fun (key : Menge.Sorted Attribute.compare) .
                      Menge.Sorted.test.included key
                        (Menge.Sorted.insert a (Menge.Sorted.empty Attribute.compare)))
                   keys1 with
           | List.Nil      => List.Nil
           | List.Cons _ _ => keys2
           end))%list
  | Expression.Aggregate ks _ _ =>
      List.Cons (Menge.Sorted.convert.from.list Attribute.compare ks) List.Nil
  | Expression.Project c e' =>
      List.filter
        (fun (key : Menge.Sorted Attribute.compare) .
           Menge.Sorted.test.included key (Menge.Sorted.convert.from.list Attribute.compare c))
        (keys s e')
  | Expression.Distinct e' =>
      match e' with
      | Expression.Project c _ =>
          List.Cons (Menge.Sorted.convert.from.list Attribute.compare c) (keys s e')
      | _ => keys s e'
      end
  | Expression.SemiJoin _ _ e1 _ =>
      keys s e1
  | Expression.LeftJoin _ b e1 e2 =>
      let keys1 := keys s e1 in
      let keys2 := keys s e2 in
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
               List.map (fun (key2 : Menge.Sorted Attribute.compare) . Menge.Sorted.union key1 key2)
                 keys2))%list
  end.

End Multiplicity. (* Multiplicity *)

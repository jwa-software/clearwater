(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Elaboration: the text of a query of SQL into an expression of the core
   language. Parsing is done before it, by the parser of PostgreSQL itself
   through [pg_query], which gives the tree as JSON. Elaboration is trusted:
   no theorem speaks of it. It takes the fragment that the core language
   expresses and rejects everything else. It never guesses, since a query
   elaborated wrongly could be admitted by a check that is right. *)

(* [Clearwater] has a [List] and a [String] of its own, which [open
   Clearwater] puts in front of OCaml's, so OCaml's are written [Stdlib.List]
   and [Stdlib.String]. *)
open Clearwater
open Yojson.Safe.Util

(* Why a query was not elaborated. [message] says what could not be
   expressed, in the words of SQL; [location] is its byte offset in the text
   of the query, where [pg_query] gives one. *)
type failure =
  { message : string
  ; location : int option
  }

(* Raised wherever a part of the query lies outside the fragment, and turned
   into the [Error] of [elaborate]. *)
exception Rejected of failure

(* Stops the elaboration of a query.
   [location] is the byte offset of the part rejected, if known, and
   [message] says what could not be expressed. Returns nothing: it raises
   [Rejected]. *)
let reject ?location message = raise (Rejected { message; location })

(* The byte offset that a node of the tree gives, if it gives one.
   [body] is the body of the node. Returns the offset, or [None]. *)
let location_in body =
  match body with
  | `Assoc _ -> member "location" body |> to_int_option
  | _ -> None
;;

(* An OCaml string of ASCII characters as the extracted string it spells.
   [s] is the string. Returns the [Ascii.String], kept by the extraction as
   the list of its characters. *)
let ascii_string s =
  let byte_of_code n =
    let bit i = if (n lsr i) land 1 = 1 then Bit.One else Bit.Zero in
    Byte.Coq_introduction (bit 7, bit 6, bit 5, bit 4, bit 3, bit 2, bit 1, bit 0)
  in
  Ascii.String.Coq_convert.Coq_from.list
    (Stdlib.List.map
       (fun c -> Ascii.Coq_convert.Coq_from.byte (byte_of_code (Char.code c)))
       (Stdlib.List.of_seq (Stdlib.String.to_seq s)))
;;

(* An OCaml integer as the extracted [Bin.Signed], a sign over the binary
   digits of the magnitude.
   [n] is the integer. Returns [Zero], or [Positive] or [Negative] of the
   magnitude as a [Nat.Fast]: [Unity] is one, [AppendZero b] is twice [b] and
   [AppendOne b] twice [b] and one, so the digits are built from the least
   significant up. *)
let integer n =
  let rec go k =
    if k = 1
    then Nat.Fast.Unity
    else if k mod 2 = 0
    then Nat.Fast.AppendZero (go (k / 2))
    else Nat.Fast.AppendOne (go (k / 2))
  in
  if n = 0
  then Bin.Signed.Zero
  else if n > 0
  then Bin.Signed.Positive (go n)
  else Bin.Signed.Negative (go (-n))
;;

(* An attribute, from the body of a [ColumnRef]. Only a column written with
   the table alias of its relation, as [p.id] after [FROM patient p], is
   taken: an unqualified column would have to be found in the signature,
   which elaboration does not do. Every alias here is a table alias.
   [body] is the body of the node. Returns the pair of the table alias and
   the column. *)
let attribute body =
  match member "fields" body |> to_list with
  | [ `Assoc [ ("String", alias) ]; `Assoc [ ("String", column) ] ] ->
    ( ascii_string (member "str" alias |> to_string)
    , ascii_string (member "str" column |> to_string) )
  | _ ->
    reject
      ?location:(location_in body)
      "a column must be written with the alias of its relation, as p.id"
;;

(* An operand of a comparison: a column, or a constant that is a text or an
   integer. An integer is the number over one, since a number of the core
   language is a rational. A [NULL] written as a constant is not taken: SQL
   compares nothing with it, and [IS NULL] says what is meant.
   [json] is the node. Returns the operand. *)
let operand json =
  match json with
  | `Assoc [ ("ColumnRef", body) ] -> Operand.Attribute (attribute body)
  | `Assoc [ ("A_Const", body) ] ->
    (match member "val" body with
     | `Assoc [ ("String", s) ] ->
       Operand.Constant (Value.Text (ascii_string (member "str" s |> to_string)))
     | `Assoc [ ("Integer", i) ] ->
       Operand.Constant
         (Value.Number
            (Rational.Fast.Coq_convert.Coq_from.Coq_bin.signed
               (integer (member "ival" i |> to_int))))
     | _ -> reject ?location:(location_in body) "a constant must be a text or an integer")
  | `Assoc [ (kind, body) ] ->
    reject
      ?location:(location_in body)
      ("only a column or a constant may be compared, not a " ^ kind)
  | _ -> reject "an operand of an unknown form"
;;

(* A predicate: comparisons, [IN] over a list of constants, [IS NULL],
   [IS DISTINCT FROM] and their negations, and [AND], [OR], [NOT]. An [IN]
   becomes the [OR] of its equalities, the last one innermost; [NOT IN] is
   not taken. [EXISTS] and [IN] over a subquery are no predicate: [select]
   takes them as conjuncts of [WHERE], and anywhere else they are rejected.
   [json] is the node. Returns the predicate. *)
let rec predicate json =
  match json with
  | `Assoc [ ("BoolExpr", body) ] ->
    let args = member "args" body |> to_list |> Stdlib.List.map predicate in
    (match member "boolop" body |> to_string, args with
     | "AND_EXPR", first :: rest ->
       Stdlib.List.fold_left (fun p q -> Predicate.And (p, q)) first rest
     | "OR_EXPR", first :: rest ->
       Stdlib.List.fold_left (fun p q -> Predicate.Or (p, q)) first rest
     | "NOT_EXPR", [ p ] -> Predicate.Not p
     | _ -> reject ?location:(location_in body) "a connective of an unknown form")
  | `Assoc [ ("NullTest", body) ] ->
    let a = operand (member "arg" body) in
    (match member "nulltesttype" body |> to_string with
     | "IS_NULL" -> Predicate.IsNull a
     | "IS_NOT_NULL" -> Predicate.Not (Predicate.IsNull a)
     | _ -> reject ?location:(location_in body) "a test of NULL of an unknown form")
  | `Assoc [ ("A_Expr", body) ] ->
    let location = location_in body in
    let name =
      match member "name" body |> to_list with
      | [ `Assoc [ ("String", s) ] ] -> member "str" s |> to_string
      | _ -> ""
    in
    (match member "kind" body |> to_string, name with
     | "AEXPR_OP", _ ->
       let comparator =
         match name with
         | "=" -> Comparator.EqualTo
         | "<>" -> Comparator.NotEqualTo
         | "<" -> Comparator.LessThan
         | "<=" -> Comparator.LessThanOrEqualTo
         | ">" -> Comparator.GreaterThan
         | ">=" -> Comparator.GreaterThanOrEqualTo
         | _ -> reject ?location ("the operator " ^ name ^ " is not a comparison")
       in
       Predicate.Comparison
         (comparator, operand (member "lexpr" body), operand (member "rexpr" body))
     | "AEXPR_IN", "=" ->
       let a = operand (member "lexpr" body) in
       let equalities =
         Stdlib.List.map
           (fun item -> Predicate.Comparison (Comparator.EqualTo, a, operand item))
           (member "rexpr" body |> member "List" |> member "items" |> to_list)
       in
       (match Stdlib.List.rev equalities with
        | last :: before ->
          Stdlib.List.fold_left (fun q p -> Predicate.Or (p, q)) last before
        | [] -> reject ?location "IN over an empty list")
     | "AEXPR_DISTINCT", _ ->
       Predicate.IsDistinctFrom
         (operand (member "lexpr" body), operand (member "rexpr" body))
     | "AEXPR_NOT_DISTINCT", _ ->
       Predicate.Not
         (Predicate.IsDistinctFrom
            (operand (member "lexpr" body), operand (member "rexpr" body)))
     | kind, _ ->
       reject ?location ("the expression " ^ kind ^ " " ^ name ^ " is not taken"))
  | `Assoc [ ("SubLink", body) ] ->
    reject
      ?location:(location_in body)
      "EXISTS and IN over a subquery are taken only as a condition of WHERE joined by \
       AND, not under NOT or OR, in ON, or inside a subquery"
  | `Assoc [ (kind, body) ] ->
    reject ?location:(location_in body) ("a condition may not be a " ^ kind)
  | _ -> reject "a condition of an unknown form"
;;

(* The aliases that a predicate speaks of, each once.
   [p] is the predicate. Returns the aliases, in the order they first
   occur. *)
let aliases p =
  let of_operand o =
    match o with
    | Operand.Attribute (alias, _) -> [ alias ]
    | Operand.Constant _ -> []
  in
  let rec go p =
    match p with
    | Predicate.Comparison (_, a, b) -> of_operand a @ of_operand b
    | Predicate.IsNull a -> of_operand a
    | Predicate.IsDistinctFrom (a, b) -> of_operand a @ of_operand b
    | Predicate.And (q, r) | Predicate.Or (q, r) -> go q @ go r
    | Predicate.Not q -> go q
  in
  Stdlib.List.fold_left
    (fun seen a -> if Stdlib.List.mem a seen then seen else seen @ [ a ])
    []
    (go p)
;;

(* The conjunction of some predicates, the first outermost.
   [ps] is the list, not empty. Returns their [AND]. *)
let conjunction ps =
  match Stdlib.List.rev ps with
  | last :: before -> Stdlib.List.fold_left (fun q p -> Predicate.And (p, q)) last before
  | [] -> invalid_arg "conjunction: no predicate"
;;

(* The table aliases of the scans of an expression.
   [e] is the expression. Returns the aliases, left to right. *)
let rec scan_aliases e =
  match e with
  | Expression.Scan (_, alias) -> [ alias ]
  | Expression.Filter (_, e')
  | Expression.Aggregate (_, _, e')
  | Expression.Project (_, e')
  | Expression.Distinct e' -> scan_aliases e'
  | Expression.Join (_, _, e1, e2)
  | Expression.LeftJoin (_, _, e1, e2)
  | Expression.SemiJoin (_, _, e1, e2) -> scan_aliases e1 @ scan_aliases e2
;;

(* Each conjunct put as far down as SQL allows. A conjunct goes on the scan
   of the alias it speaks of, as one filter directly above the scan, the
   conjuncts in the order given; below an inner join it may go to either
   side. A conjunct that speaks of the right side of a left join stays
   directly above that join: below it, it would only take partners away,
   and a tuple of the left side left without one would be kept with [NULL]
   instead of being removed. A conjunct is not moved
   below a projection, which may drop the attribute it speaks of, nor below
   [Distinct] or a semijoin; FROM never elaborates into either, so that case
   is rejected rather than guessed.
   [conjuncts] are the conjuncts, each speaking of one alias, and [e] is the
   expression. Returns [e] with the filters in place. *)
let rec place_filters conjuncts e =
  match e with
  | Expression.Scan (_, alias) ->
    (match Stdlib.List.filter (fun p -> aliases p = [ alias ]) conjuncts with
     | [] -> e
     | ps -> Expression.Filter (conjunction ps, e))
  | Expression.Join (a, b, e1, e2) ->
    Expression.Join (a, b, place_filters conjuncts e1, place_filters conjuncts e2)
  | Expression.LeftJoin (a, b, e1, e2) ->
    let right = scan_aliases e2 in
    let above, below =
      Stdlib.List.partition
        (fun p -> Stdlib.List.for_all (fun x -> Stdlib.List.mem x right) (aliases p))
        conjuncts
    in
    let joined = Expression.LeftJoin (a, b, place_filters below e1, e2) in
    (match above with
     | [] -> joined
     | ps -> Expression.Filter (conjunction ps, joined))
  | Expression.Filter (p, e') -> Expression.Filter (p, place_filters conjuncts e')
  | Expression.Aggregate (ks, gs, e') ->
    Expression.Aggregate (ks, gs, place_filters conjuncts e')
  | Expression.Project _ | Expression.Distinct _ | Expression.SemiJoin _ ->
    reject "a projection, DISTINCT or EXISTS inside FROM is not taken"
;;

(* An item of [FROM]: a table under a table alias, or an inner or left
   join of two items on one equality of an attribute of each side. Every
   other conjunct of an [ON] must speak of one alias only. For an inner join
   it is returned, to be put on the scan of that alias with the conjuncts of
   [WHERE]. For a left join it must speak of the right side, and it is put
   there at once, with the conjuncts of the [ON]s inside that side: it
   decides which tuples of the right side are partners, and a conjunct of
   [WHERE] on that side, which removes rows of the result, must not be put
   with it. A conjunct of a left join's [ON] on its left side removes no
   tuple of the left side, which no operator expresses, so it is rejected.
   A table is the relation that the interpretation says it holds; with no
   interpretation it is the relation of its own name, and may not be named
   with a namespace. A table written without an alias takes its name as its
   table alias. An alias bound twice is rejected: PostgreSQL would refuse
   the query when it runs it, and the filters of the two scans could not be
   told apart.
   [interpretation] is the interpretation, if one is given, and [json] the
   node. Returns the expression, the aliases of its scans, and
   the conjuncts of the [ON]s of its inner joins that are not join keys and
   are not inside the right side of a left join. *)
let rec from_item interpretation json =
  match json with
  | `Assoc [ ("RangeVar", body) ] ->
    let location = location_in body in
    let table = member "relname" body |> to_string in
    let relation =
      match interpretation, member "schemaname" body with
      | None, `Null -> table
      | None, _ -> reject ?location "a relation is named without its namespace"
      | Some i, namespace ->
        (match Interpretation.find i (to_string_option namespace) table with
         | Some r -> r
         | None ->
           reject
             ?location
             ("the table "
              ^ table
              ^ " is no relation of the interpretation, whose namespace is "
              ^ i.Interpretation.namespace))
    in
    let alias =
      match member "alias" body with
      | `Null -> table
      | a -> member "aliasname" a |> to_string
    in
    Expression.Scan (ascii_string relation, ascii_string alias), [ alias ], []
  | `Assoc [ ("JoinExpr", body) ] ->
    let location =
      match member "larg" body with
      | `Assoc [ (_, b) ] -> location_in b
      | _ -> None
    in
    let left_join =
      match member "jointype" body |> to_string with
      | "JOIN_INNER" -> false
      | "JOIN_LEFT" -> true
      | _ -> reject ?location "only an inner JOIN and a LEFT JOIN are taken"
    in
    if member "isNatural" body <> `Null || member "usingClause" body <> `Null
    then reject ?location "a JOIN is written with ON";
    let left, left_aliases, left_rest = from_item interpretation (member "larg" body) in
    let right, right_aliases, right_rest =
      from_item interpretation (member "rarg" body)
    in
    Stdlib.List.iter
      (fun a ->
         if Stdlib.List.mem a left_aliases
         then reject ?location ("the alias " ^ a ^ " is bound twice in FROM"))
      right_aliases;
    let left_side = Stdlib.List.map ascii_string left_aliases in
    let right_side = Stdlib.List.map ascii_string right_aliases in
    let quals =
      match member "quals" body with
      | `Null -> reject ?location "a JOIN needs an ON"
      | q -> Predicate.conjuncts (predicate q)
    in
    let key, rest =
      Stdlib.List.partition
        (fun p ->
           match p with
           | Predicate.Comparison
               (Comparator.EqualTo, Operand.Attribute (x, _), Operand.Attribute (y, _)) ->
             (Stdlib.List.mem x left_side && Stdlib.List.mem y right_side)
             || (Stdlib.List.mem y left_side && Stdlib.List.mem x right_side)
           | _ -> false)
        quals
    in
    let a, b =
      match key with
      | [ Predicate.Comparison (_, Operand.Attribute x, Operand.Attribute y) ] ->
        if Stdlib.List.mem (fst x) left_side then x, y else y, x
      | [] -> reject ?location "an ON needs an equality of a column of each side"
      | _ -> reject ?location "a JOIN on more than one equality is not taken"
    in
    Stdlib.List.iter
      (fun p ->
         match aliases p with
         | [ _ ] -> ()
         | _ ->
           reject
             ?location
             "a condition of an ON must speak of one relation, or be its key")
      rest;
    if left_join
    then (
      Stdlib.List.iter
        (fun p ->
           match aliases p with
           | [ x ] when Stdlib.List.mem x right_side -> ()
           | _ ->
             reject
               ?location
               "a condition of the ON of a LEFT JOIN must speak of its right side, or be \
                its key")
        rest;
      ( Expression.LeftJoin (a, b, left, place_filters (right_rest @ rest) right)
      , left_aliases @ right_aliases
      , left_rest ))
    else
      ( Expression.Join (a, b, left, right)
      , left_aliases @ right_aliases
      , left_rest @ right_rest @ rest )
  | `Assoc [ (kind, body) ] ->
    reject ?location:(location_in body) ("FROM may not hold a " ^ kind)
  | _ -> reject "FROM of an unknown form"
;;

(* The subquery of an [EXISTS] or of an [IN], as the right side of a
   semijoin. Its [SELECT] has one item in [FROM], an optional [WHERE], and no
   other clause. The [WHERE] of an [EXISTS] holds exactly one equality of a
   column of the subquery with a column of the query: the condition of the
   semijoin. An [IN] gives that equality itself, between its column and the
   one column that the subquery selects, and its subquery may not speak of
   the query. Every other conjunct speaks of one alias of the subquery and is
   put on its scan. The [SELECT] of an [EXISTS] holds constants or columns,
   whose values do not matter; an aggregate there would give a row even with
   no partner, so it is rejected. An alias bound both in the query and in
   the subquery is rejected: SQL reads it as the inner one, and the filters
   of the two could not be told apart.
   [interpretation] is the interpretation, if one is given, [outer] the
   aliases that the [FROM] of the query binds and [body] the body of the
   [SubLink]. Returns the expression of the subquery, and the
   attribute of the query and the attribute of the subquery that the
   semijoin compares. *)
let subquery interpretation outer body =
  let location = location_in body in
  let statement =
    match member "subselect" body with
    | `Assoc [ ("SelectStmt", s) ] -> s
    | _ -> reject ?location "a subquery of an unknown form"
  in
  if member "op" statement <> `String "SETOP_NONE"
  then reject ?location "UNION, INTERSECT and EXCEPT are not taken";
  let known = [ "targetList"; "fromClause"; "whereClause"; "op"; "limitOption" ] in
  Stdlib.List.iter
    (fun (k, _) ->
       if not (Stdlib.List.mem k known)
       then reject ?location ("the clause " ^ k ^ " is not taken in a subquery"))
    (to_assoc statement);
  if member "limitOption" statement <> `String "LIMIT_OPTION_DEFAULT"
  then reject ?location "LIMIT is not taken";
  let inner, inner_aliases, on_rest =
    match member "fromClause" statement with
    | `List [ item ] -> from_item interpretation item
    | _ -> reject ?location "FROM of a subquery must hold one item; join with JOIN ... ON"
  in
  Stdlib.List.iter
    (fun a ->
       if Stdlib.List.mem a outer
       then
         reject
           ?location
           ("the alias " ^ a ^ " is bound both in the query and in a subquery"))
    inner_aliases;
  let outer_side = Stdlib.List.map ascii_string outer in
  let inner_side = Stdlib.List.map ascii_string inner_aliases in
  let conjuncts =
    match member "whereClause" statement with
    | `Null -> []
    | w -> Predicate.conjuncts (predicate w)
  in
  let links, rest =
    Stdlib.List.partition
      (fun p ->
         match p with
         | Predicate.Comparison
             (Comparator.EqualTo, Operand.Attribute (x, _), Operand.Attribute (y, _)) ->
           (Stdlib.List.mem x outer_side && Stdlib.List.mem y inner_side)
           || (Stdlib.List.mem y outer_side && Stdlib.List.mem x inner_side)
         | _ -> false)
      conjuncts
  in
  Stdlib.List.iter
    (fun p ->
       match aliases p with
       | [ x ] when Stdlib.List.mem x inner_side -> ()
       | _ ->
         reject
           ?location
           "a condition of a subquery must speak of one relation of the subquery, or be \
            the one equality that links it to the query")
    rest;
  let targets =
    Stdlib.List.map
      (fun t ->
         match t with
         | `Assoc [ ("ResTarget", tb) ] -> member "val" tb
         | _ -> reject ?location "SELECT of an unknown form")
      (member "targetList" statement |> to_list)
  in
  let a, b =
    match member "subLinkType" body |> to_string with
    | "EXISTS_SUBLINK" ->
      Stdlib.List.iter
        (fun v ->
           match v with
           | `Assoc [ ("A_Const", _) ] | `Assoc [ ("ColumnRef", _) ] -> ()
           | _ ->
             reject ?location "the SELECT of EXISTS may hold constants and columns only")
        targets;
      (match links with
       | [ Predicate.Comparison (_, Operand.Attribute x, Operand.Attribute y) ] ->
         if Stdlib.List.mem (fst x) outer_side then x, y else y, x
       | [] ->
         reject
           ?location
           "EXISTS needs one equality of a column of the subquery with a column of the \
            query"
       | _ ->
         reject ?location "EXISTS on more than one equality with the query is not taken")
    | "ANY_SUBLINK" ->
      (match member "operName" body with
       | `Null -> ()
       | `List [ `Assoc [ ("String", s) ] ] when member "str" s = `String "=" -> ()
       | _ -> reject ?location "only IN and = ANY over a subquery are taken");
      if links <> []
      then reject ?location "the subquery of an IN may not speak of the query";
      let x =
        match member "testexpr" body with
        | `Assoc [ ("ColumnRef", cb) ] -> attribute cb
        | _ -> reject ?location "IN over a subquery is taken for one column"
      in
      if not (Stdlib.List.mem (fst x) outer_side)
      then reject ?location "a column names an alias that FROM does not bind";
      let y =
        match targets with
        | [ `Assoc [ ("ColumnRef", cb) ] ] -> attribute cb
        | _ -> reject ?location "the subquery of an IN must select one column"
      in
      if not (Stdlib.List.mem (fst y) inner_side)
      then reject ?location "the subquery of an IN must select a column of its own FROM";
      x, y
    | kind -> reject ?location ("a subquery of the kind " ^ kind ^ " is not taken")
  in
  place_filters (on_rest @ rest) inner, a, b
;;

(* An item of [SELECT]. [Aggregator] is [COUNT] over all rows, or [COUNT],
   [SUM], [AVG], [MIN], [MAX] of a column; [DistinctCount] is
   [COUNT(DISTINCT ...)] of a column; [Column] is a column, which must then
   be among the columns of [GROUP BY]. *)
type select_item =
  | Aggregator of Aggregator.coq_T
  | DistinctCount of (Ascii.String.coq_T * Ascii.String.coq_T)
  | Column of (Ascii.String.coq_T * Ascii.String.coq_T)

(* An item of [SELECT], read from the tree. An aggregate other than [COUNT]
   with [DISTINCT], and an aggregate with a [FILTER] or a window, are not
   taken.
   [json] is the value of the [ResTarget]. Returns the item. *)
let read_select_item json =
  match json with
  | `Assoc [ ("FuncCall", body) ] ->
    let location = location_in body in
    let known = [ "funcname"; "args"; "agg_star"; "agg_distinct"; "location" ] in
    Stdlib.List.iter
      (fun (k, _) ->
         if not (Stdlib.List.mem k known)
         then reject ?location ("an aggregate with " ^ k ^ " is not taken"))
      (to_assoc body);
    let name =
      match member "funcname" body |> to_list with
      | [ `Assoc [ ("String", s) ] ] -> member "str" s |> to_string
      | _ -> reject ?location "an aggregate of an unknown name"
    in
    let column () =
      match member "args" body with
      | `List [ `Assoc [ ("ColumnRef", c) ] ] -> attribute c
      | _ -> reject ?location (name ^ " takes one column")
    in
    (match name, member "agg_star" body, member "agg_distinct" body with
     | "count", `Bool true, `Null -> Aggregator Aggregator.Count
     | "count", `Null, `Null -> Aggregator (Aggregator.CountOf (column ()))
     | "count", `Null, `Bool true -> DistinctCount (column ())
     | "sum", `Null, `Null -> Aggregator (Aggregator.Sum (column ()))
     | "avg", `Null, `Null -> Aggregator (Aggregator.Average (column ()))
     | "min", `Null, `Null -> Aggregator (Aggregator.Minimum (column ()))
     | "max", `Null, `Null -> Aggregator (Aggregator.Maximum (column ()))
     | _, _, `Bool true ->
       reject ?location ("the aggregate " ^ name ^ " with DISTINCT is not taken")
     | _ -> reject ?location ("the aggregate " ^ name ^ " is not taken"))
  | `Assoc [ ("ColumnRef", body) ] -> Column (attribute body)
  | `Assoc [ (kind, body) ] ->
    reject
      ?location:(location_in body)
      ("SELECT may hold an aggregate or a column, not a " ^ kind)
  | _ -> reject "SELECT of an unknown form"
;;

(* A [SELECT] statement: one item in [FROM], an optional [WHERE] and
   [GROUP BY], and in [SELECT] at least one aggregate, and otherwise columns
   of [GROUP BY]. Every other clause is rejected. An [EXISTS] or an [IN] over
   a subquery that is a conjunct of [WHERE] puts a semijoin above the body,
   the first one innermost. Only the conjuncts that the parser gives as the
   arguments of one [AND] are looked at for them; one inside parentheses
   further down is rejected by [predicate].
   [COUNT(DISTINCT x)] is taken as the one aggregate of a query, the
   others needing the body as it is: it is [COUNT(x)] over the body
   projected on the columns of [GROUP BY] and [x], each tuple once. A tuple
   whose [x] is [NULL] is kept there and counted as zero, so a group whose
   every [x] is [NULL] has the count 0, as in SQL.
   [interpretation] is the interpretation, if one is given, and [body] the
   body of the [SelectStmt]. Returns the [Aggregate] expression. *)
let select interpretation body =
  let known =
    [ "targetList"; "fromClause"; "whereClause"; "groupClause"; "op"; "limitOption" ]
  in
  (* The set operations first: their statement holds [larg] and [rarg] in
     place of the clauses of one query, which the list of known clauses
     would name less clearly. *)
  if member "op" body <> `String "SETOP_NONE"
  then reject "UNION, INTERSECT and EXCEPT are not taken";
  Stdlib.List.iter
    (fun (k, _) ->
       if not (Stdlib.List.mem k known) then reject ("the clause " ^ k ^ " is not taken"))
    (to_assoc body);
  if member "limitOption" body <> `String "LIMIT_OPTION_DEFAULT"
  then reject "LIMIT is not taken";
  let from, from_aliases, on_rest =
    match member "fromClause" body with
    | `List [ item ] -> from_item interpretation item
    | _ -> reject "FROM must hold one item; join with JOIN ... ON"
  in
  let bound = Stdlib.List.map ascii_string from_aliases in
  let known_alias location a =
    if not (Stdlib.List.mem a bound)
    then reject ?location "a column names an alias that FROM does not bind"
  in
  let where_items =
    match member "whereClause" body with
    | `Null -> []
    | `Assoc [ ("BoolExpr", b) ] when member "boolop" b = `String "AND_EXPR" ->
      member "args" b |> to_list
    | w -> [ w ]
  in
  let sublinks, others =
    Stdlib.List.partition
      (fun w ->
         match w with
         | `Assoc [ ("SubLink", _) ] -> true
         | _ -> false)
      where_items
  in
  let where =
    Stdlib.List.concat_map (fun w -> Predicate.conjuncts (predicate w)) others
  in
  Stdlib.List.iter
    (fun p ->
       match aliases p with
       | [ a ] -> known_alias None a
       | _ -> reject "a condition of WHERE must speak of one relation")
    where;
  let subqueries =
    Stdlib.List.map
      (fun w ->
         match w with
         | `Assoc [ ("SubLink", sb) ] -> subquery interpretation from_aliases sb
         | _ -> reject "a subquery of an unknown form")
      sublinks
  in
  let filtered =
    Stdlib.List.fold_left
      (fun e (sub, a, b) -> Expression.SemiJoin (a, b, e, sub))
      (place_filters (on_rest @ where) from)
      subqueries
  in
  let keys =
    match member "groupClause" body with
    | `Null -> []
    | g ->
      Stdlib.List.map
        (fun c ->
           match c with
           | `Assoc [ ("ColumnRef", cb) ] ->
             let k = attribute cb in
             known_alias (location_in cb) (fst k);
             k
           | _ -> reject "GROUP BY may hold columns only")
        (to_list g)
  in
  let items =
    Stdlib.List.map
      (fun t ->
         match t with
         | `Assoc [ ("ResTarget", tb) ] -> read_select_item (member "val" tb)
         | _ -> reject "SELECT of an unknown form")
      (member "targetList" body |> to_list)
  in
  Stdlib.List.iter
    (fun item ->
       match item with
       | Column k ->
         if not (Stdlib.List.mem k keys)
         then reject "a column of SELECT must be in GROUP BY"
       | Aggregator
           ( Aggregator.CountOf k
           | Aggregator.Sum k
           | Aggregator.Average k
           | Aggregator.Minimum k
           | Aggregator.Maximum k )
       | DistinctCount k -> known_alias None (fst k)
       | Aggregator Aggregator.Count -> ())
    items;
  let aggregators =
    Stdlib.List.filter_map
      (fun item ->
         match item with
         | Aggregator g -> Some g
         | _ -> None)
      items
  in
  let distinct_counts =
    Stdlib.List.filter_map
      (fun item ->
         match item with
         | DistinctCount x -> Some x
         | _ -> None)
      items
  in
  match aggregators, distinct_counts, keys with
  | [], [], _ -> reject "a query must aggregate: COUNT, SUM, AVG, MIN or MAX"
  | _, [], _ -> Expression.Aggregate (keys, aggregators, filtered)
  | [], [ x ], _ ->
    let kept = if Stdlib.List.mem x keys then keys else keys @ [ x ] in
    Expression.Aggregate
      ( keys
      , [ Aggregator.CountOf x ]
      , Expression.Distinct (Expression.Project (kept, filtered)) )
  | _ -> reject "COUNT(DISTINCT ...) is taken only as the one aggregate of a query"
;;

(* The expression that a query of SQL elaborates into.
   [interpretation] says which relation each table of the query holds; left
   out, a table is the relation of its own name, as in a signature's
   validity. [text] is the query. Returns [Ok] of the expression, or
   [Error] of why it was not elaborated: a syntax error from PostgreSQL's
   parser, or a part of the query outside the fragment. *)
let elaborate ?interpretation text =
  match Pg_query.parse text with
  | Error message -> Error { message; location = None }
  | Ok json ->
    (try
       match Yojson.Safe.from_string json |> member "stmts" |> to_list with
       | [ statement ] ->
         (match member "stmt" statement with
          | `Assoc [ ("SelectStmt", body) ] -> Ok (select interpretation body)
          | `Assoc [ (kind, _) ] ->
            Error { message = "a query is one SELECT, not a " ^ kind; location = None }
          | _ -> Error { message = "a statement of an unknown form"; location = None })
       | _ ->
         Error { message = "the text must hold exactly one statement"; location = None }
     with
     | Rejected failure -> Error failure
     | Type_error (message, _) ->
       Error
         { message = "the parse tree has an unexpected form: " ^ message
         ; location = None
         })
;;

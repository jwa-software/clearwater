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
   not taken.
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

(* An item of [FROM]: a relation under a table alias, or an inner join of
   two items on one equality of an attribute of each side. Every other
   conjunct of an [ON] must speak of one alias only; it is returned, to be
   put on the scan of that alias. A relation written without an alias takes
   its name as its table alias. An alias bound twice is rejected: PostgreSQL
   would refuse the query when it runs it, and the filters of the two scans
   could not be told apart.
   [json] is the node. Returns the expression, the aliases of its scans, and
   the conjuncts of its [ON]s that are not join keys. *)
let rec from_item json =
  match json with
  | `Assoc [ ("RangeVar", body) ] ->
    let location = location_in body in
    if member "schemaname" body <> `Null
    then reject ?location "a relation is named without its namespace";
    let name = member "relname" body |> to_string in
    let alias =
      match member "alias" body with
      | `Null -> name
      | a -> member "aliasname" a |> to_string
    in
    Expression.Scan (ascii_string name, ascii_string alias), [ alias ], []
  | `Assoc [ ("JoinExpr", body) ] ->
    let location =
      match member "larg" body with
      | `Assoc [ (_, b) ] -> location_in b
      | _ -> None
    in
    if member "jointype" body |> to_string <> "JOIN_INNER"
    then reject ?location "only an inner JOIN is taken";
    if member "isNatural" body <> `Null || member "usingClause" body <> `Null
    then reject ?location "a JOIN is written with ON";
    let left, left_aliases, left_rest = from_item (member "larg" body) in
    let right, right_aliases, right_rest = from_item (member "rarg" body) in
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
    ( Expression.Join (a, b, left, right)
    , left_aliases @ right_aliases
    , left_rest @ right_rest @ rest )
  | `Assoc [ (kind, body) ] ->
    reject ?location:(location_in body) ("FROM may not hold a " ^ kind)
  | _ -> reject "FROM of an unknown form"
;;

(* Each conjunct put on the scan of the alias it speaks of, as one filter
   directly above the scan, the conjuncts in the order given. All joins of
   the fragment are inner, so a conjunct of [WHERE] may go down to its scan.
   A conjunct is not moved below a projection, which may drop the attribute
   it speaks of, nor below [Distinct], a semijoin or a left join, where a
   condition on the right side changes which tuples of the left have a
   partner; FROM never elaborates into any of them, so that case is
   rejected rather than guessed.
   [groups] pairs aliases with their conjuncts and [e] is the expression.
   Returns [e] with the filters in place. *)
let rec place_filters groups e =
  match e with
  | Expression.Scan (_, alias) ->
    (match Stdlib.List.assoc_opt alias groups with
     | Some (_ :: _ as ps) -> Expression.Filter (conjunction ps, e)
     | _ -> e)
  | Expression.Join (a, b, e1, e2) ->
    Expression.Join (a, b, place_filters groups e1, place_filters groups e2)
  | Expression.Filter (p, e') -> Expression.Filter (p, place_filters groups e')
  | Expression.Aggregate (ks, gs, e') ->
    Expression.Aggregate (ks, gs, place_filters groups e')
  | Expression.Project _
  | Expression.Distinct _
  | Expression.SemiJoin _
  | Expression.LeftJoin _ ->
    reject "a projection, DISTINCT, EXISTS or LEFT JOIN inside FROM is not taken"
;;

(* An item of [SELECT] that aggregates: [COUNT] over all rows, or [SUM],
   [AVG], [MIN], [MAX] of a column; [None] for a column, which must then be
   among the columns of [GROUP BY]. [COUNT] of a column, and an aggregate
   with [DISTINCT], a [FILTER] or a window, are not taken.
   [json] is the value of the [ResTarget]. Returns the aggregator, or [None]
   with the attribute. *)
let aggregator json =
  match json with
  | `Assoc [ ("FuncCall", body) ] ->
    let location = location_in body in
    let known = [ "funcname"; "args"; "agg_star"; "location" ] in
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
    (match name, member "agg_star" body with
     | "count", `Bool true -> Some Aggregator.Count, None
     | "sum", `Null -> Some (Aggregator.Sum (column ())), None
     | "avg", `Null -> Some (Aggregator.Average (column ())), None
     | "min", `Null -> Some (Aggregator.Minimum (column ())), None
     | "max", `Null -> Some (Aggregator.Maximum (column ())), None
     | _ -> reject ?location ("the aggregate " ^ name ^ " is not taken"))
  | `Assoc [ ("ColumnRef", body) ] -> None, Some (attribute body)
  | `Assoc [ (kind, body) ] ->
    reject
      ?location:(location_in body)
      ("SELECT may hold an aggregate or a column, not a " ^ kind)
  | _ -> reject "SELECT of an unknown form"
;;

(* A [SELECT] statement: one item in [FROM], an optional [WHERE] and
   [GROUP BY], and in [SELECT] at least one aggregate, and otherwise columns
   of [GROUP BY]. Every other clause is rejected.
   [body] is the body of the [SelectStmt]. Returns the [Aggregate]
   expression. *)
let select body =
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
    | `List [ item ] -> from_item item
    | _ -> reject "FROM must hold one item; join with JOIN ... ON"
  in
  let bound = Stdlib.List.map ascii_string from_aliases in
  let known_alias location a =
    if not (Stdlib.List.mem a bound)
    then reject ?location "a column names an alias that FROM does not bind"
  in
  let where =
    match member "whereClause" body with
    | `Null -> []
    | w -> Predicate.conjuncts (predicate w)
  in
  Stdlib.List.iter
    (fun p ->
       match aliases p with
       | [ a ] -> known_alias None a
       | _ -> reject "a condition of WHERE must speak of one relation")
    where;
  let conjuncts = on_rest @ where in
  let groups =
    Stdlib.List.map
      (fun a -> a, Stdlib.List.filter (fun p -> aliases p = [ a ]) conjuncts)
      bound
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
         | `Assoc [ ("ResTarget", tb) ] -> aggregator (member "val" tb)
         | _ -> reject "SELECT of an unknown form")
      (member "targetList" body |> to_list)
  in
  let aggregators =
    Stdlib.List.filter_map
      (fun (g, c) ->
         (match c with
          | Some k ->
            if not (Stdlib.List.mem k keys)
            then reject "a column of SELECT must be in GROUP BY"
          | None -> ());
         (match g with
          | Some
              ( Aggregator.Sum k
              | Aggregator.Average k
              | Aggregator.Minimum k
              | Aggregator.Maximum k ) -> known_alias None (fst k)
          | _ -> ());
         g)
      items
  in
  if aggregators = [] then reject "a query must aggregate: COUNT, SUM, AVG, MIN or MAX";
  Expression.Aggregate (keys, aggregators, place_filters groups from)
;;

(* The expression that a query of SQL elaborates into.
   [text] is the query. Returns [Ok] of the expression, or [Error] of why
   it was not elaborated: a syntax error from PostgreSQL's parser, or a part
   of the query outside the fragment. *)
let elaborate text =
  match Pg_query.parse text with
  | Error message -> Error { message; location = None }
  | Ok json ->
    (try
       match Yojson.Safe.from_string json |> member "stmts" |> to_list with
       | [ statement ] ->
         (match member "stmt" statement with
          | `Assoc [ ("SelectStmt", body) ] -> Ok (select body)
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

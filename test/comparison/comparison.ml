(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The comparison of the semantics with PostgreSQL. Random small databases
   over the data model of [tables], and random queries of the whole fragment
   of SQL that elaboration takes, each query taking two ways: PostgreSQL runs
   its text, and elaboration turns it into an expression that the extracted
   semantics evaluates in the natural numbers on the same rows. The two
   results are compared as bags. For a query that the check accepts, the two
   theorems are watched on PostgreSQL as well: invalid records added to the
   database change nothing, and the body, grouped by the grain with the
   grouping columns, has no group of more than one row. Every difference,
   and every query that PostgreSQL or elaboration refuses, is printed, and
   then the exit status is 1.

   The output starts with the version of the PostgreSQL server and ends with
   how often each part of the algebra occurs in the queries, which
   [coverage] names, and the counts of the run. Nothing in it depends on
   the time, so two runs of one seed on one server print the same.

   The database is the one that libpq's environment names ([PGHOST],
   [PGDATABASE], [~/.pgpass], ...). The schema [clearwater_comparison] in it
   is dropped and made again, and holds every table; its texts are compared
   by bytes, under the collation "C", as the semantics compares them. The
   queries are what is tested, so they hold their values; every statement
   that loads data passes its values as parameters. *)

(* [Clearwater] has a [List] and an [Option] of its own, which [open
   Clearwater] puts in front of OCaml's, so OCaml's are written
   [Stdlib.List] and [Stdlib.Option]. *)
open Clearwater
open Clearwater_trusted

(* What a column holds besides [NULL]: a small integer, or one of a few
   words, so that two random rows often agree. *)
type kind =
  | Integer
  | Text of string list

(* A table of the data model: its name, which is also the name of its
   relation, its columns with what each holds, and its key. *)
type table =
  { name : string
  ; columns : (string * kind) list
  ; key : string option
  }

(* The data model, as test/comparison/signature.json declares it; that file
   gives the keys and the validity, this list what the columns hold, which a
   signature does not say. The words avoid the look of numbers, so that a
   text never reads as one. *)
let tables =
  [ { name = "patient"; columns = [ "id", Integer ]; key = Some "id" }
  ; { name = "condition"
    ; columns =
        [ "id", Integer
        ; "patient_id", Integer
        ; ( "verification_status"
          , Text [ "confirmed"; "refuted"; "provisional"; "unconfirmed" ] )
        ]
    ; key = Some "id"
    }
  ; { name = "condition_coding"
    ; columns =
        [ "condition_id", Integer
        ; "system", Text [ "icd"; "snomed"; "loinc" ]
        ; "code", Text [ "E11"; "E1"; "I10"; "Z00" ]
        ]
    ; key = None
    }
  ]
;;

(* The namespace of the tables, as test/comparison/interpretation.json names
   it. *)
let schema = "clearwater_comparison"

(* A random query and what the watches of the theorems need: its [text],
   its [grain], the [body] that the second watch groups by the grain with the
   grouping columns, or [None] where the body is a [Distinct] and needs no
   watch, and whether every aggregate is [MIN] or [MAX], which the second
   theorem asks nothing of. *)
type case =
  { text : string
  ; grain : string
  ; body : string option
  ; idempotent : bool
  }

(* One element of a list, at random.
   [rng] is the state of the generator and [l] the list, not empty. Returns
   the element. *)
let pick rng l = Stdlib.List.nth l (Random.State.int rng (Stdlib.List.length l))

(* An extracted binary number as an OCaml integer: [Unity] is one,
   [AppendZero m] twice [m] and [AppendOne m] twice [m] and one.
   [n] is the number. Returns the integer. *)
let rec magnitude n =
  match n with
  | Nat.Fast.Unity -> 1
  | Nat.Fast.AppendZero m -> 2 * magnitude m
  | Nat.Fast.AppendOne m -> (2 * magnitude m) + 1
;;

(* Random rows for each table, and invalid records to add to them. A key
   takes each of its values once, so that the database fits the signature;
   every other column repeats its values and holds [NULL], an integer points
   to rows that are there and to rows that are not, and a table with no key
   holds some of its rows twice. The invalid records are refuted conditions
   under ids that no condition has, 13 to 15, which some codings point to
   already.
   [rng] is the state of the generator. Returns the rows of each table, by
   name, each row its cells in the order of the columns, [None] for [NULL];
   and the rows of the invalid conditions. *)
let random_rows rng =
  let rows =
    Stdlib.List.map
      (fun t ->
         let keys =
           match
             Stdlib.List.filter
               (fun _ -> Random.State.bool rng)
               [ 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12 ]
           with
           | [] -> [ 1 ]
           | ks -> ks
         in
         let count =
           match t.key with
           | Some _ -> Stdlib.List.length keys
           | None -> 3 + Random.State.int rng 6
         in
         let made =
           Stdlib.List.init count (fun i ->
             Stdlib.List.map
               (fun (c, k) ->
                  if Some c = t.key
                  then Some (string_of_int (Stdlib.List.nth keys i))
                  else (
                    match k with
                    | Integer ->
                      pick
                        rng
                        (None
                         :: Stdlib.List.map
                              (fun n -> Some (string_of_int n))
                              [ 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14 ])
                    | Text words ->
                      pick rng (None :: Stdlib.List.map Stdlib.Option.some words)))
               t.columns)
         in
         let repeated =
           match t.key with
           | Some _ -> []
           | None -> Stdlib.List.init (Random.State.int rng 3) (fun _ -> pick rng made)
         in
         t.name, made @ repeated)
      tables
  in
  (* The cells follow the columns of condition: id, patient_id,
     verification_status. *)
  let invalid =
    match
      Stdlib.List.filter_map
        (fun id ->
           if Random.State.bool rng
           then
             Some
               [ Some (string_of_int id)
               ; pick rng [ Some "1"; Some "2"; Some "3"; None ]
               ; Some "refuted"
               ]
           else None)
        [ 13; 14; 15 ]
    with
    | [] -> [ [ Some "13"; Some "1"; Some "refuted" ] ]
    | rs -> rs
  in
  rows, invalid
;;

(* A random condition on the columns of one scan: a comparison with a
   constant or with another column of the scan, [IN], [IS NULL],
   [IS DISTINCT FROM] and their negations, and at the top [NOT] and [OR] of
   such conditions.
   [rng] is the state of the generator, [t] and [alias] the table and the
   table alias of the scan, and [depth] 0 at the top. Returns the condition
   as SQL. *)
let rec random_condition rng (t, alias) depth =
  let roll = Random.State.int rng 10 in
  if depth = 0 && roll < 2
  then "NOT (" ^ random_condition rng (t, alias) 1 ^ ")"
  else if depth = 0 && roll < 4
  then
    "("
    ^ random_condition rng (t, alias) 1
    ^ " OR "
    ^ random_condition rng (t, alias) 1
    ^ ")"
  else (
    let column, kind = pick rng t.columns in
    let a = alias ^ "." ^ column in
    let constant =
      match kind with
      | Integer -> string_of_int (Random.State.int rng 15)
      | Text words -> "'" ^ pick rng words ^ "'"
    in
    let other =
      match kind with
      | Integer -> string_of_int (Random.State.int rng 15)
      | Text words -> "'" ^ pick rng words ^ "'"
    in
    let alike =
      Stdlib.List.filter
        (fun (c, k) ->
           c <> column
           &&
           match k, kind with
           | Integer, Integer | Text _, Text _ -> true
           | _ -> false)
        t.columns
    in
    match Random.State.int rng 9 with
    | 0 -> a ^ " IS NULL"
    | 1 -> a ^ " IS NOT NULL"
    | 2 -> a ^ " IS DISTINCT FROM " ^ constant
    | 3 -> a ^ " IS NOT DISTINCT FROM " ^ constant
    | 4 -> a ^ " IN (" ^ constant ^ ", " ^ other ^ ")"
    | 5 when alike <> [] ->
      a
      ^ " "
      ^ pick rng [ "="; "<>"; "<"; ">=" ]
      ^ " "
      ^ alias
      ^ "."
      ^ fst (pick rng alike)
    | _ -> a ^ " " ^ pick rng [ "="; "<>"; "<"; "<="; ">"; ">=" ] ^ " " ^ constant)
;;

(* A random item of FROM: scans joined from the left, each join inner or
   left, on one equality of a column of each side, most often one that
   follows a reference of the data model, with now and then a condition on
   the new scan beside it. A left join of [condition] often carries its
   validity in its ON, where it guards the scan. Every scan has a table alias
   of its own, numbered by [counter], which the subqueries of the query share.
   [rng] is the state of the generator, [counter] the number of the last
   alias, and [n] how many scans. Returns the item as SQL, and the scans,
   each its table and table alias. *)
let random_from rng counter n =
  let scans =
    Stdlib.List.init n (fun _ ->
      let t = pick rng tables in
      incr counter;
      let short =
        match t.name with
        | "patient" -> "p"
        | "condition" -> "c"
        | _ -> "cc"
      in
      t, short ^ string_of_int !counter)
  in
  let first_table, first_alias = Stdlib.List.hd scans in
  let text, _ =
    Stdlib.List.fold_left
      (fun (text, left) (t, alias) ->
         let pairs =
           Stdlib.List.concat_map
             (fun (lt, la) ->
                Stdlib.List.concat_map
                  (fun (lc, lk) ->
                     Stdlib.List.filter_map
                       (fun (rc, rk) ->
                          match lk, rk with
                          | Integer, Integer | Text _, Text _ ->
                            Some
                              ((lt.name, lc, t.name, rc), la ^ "." ^ lc, alias ^ "." ^ rc)
                          | _ -> None)
                       t.columns)
                  lt.columns)
             left
         in
         (* The references of the data model, either way round. *)
         let followed =
           Stdlib.List.filter
             (fun (names, _, _) ->
                Stdlib.List.mem
                  names
                  [ "condition", "patient_id", "patient", "id"
                  ; "patient", "id", "condition", "patient_id"
                  ; "condition_coding", "condition_id", "condition", "id"
                  ; "condition", "id", "condition_coding", "condition_id"
                  ])
             pairs
         in
         let _, l, r =
           if followed <> [] && Random.State.int rng 10 < 7
           then pick rng followed
           else pick rng pairs
         in
         let equality = if Random.State.bool rng then l ^ " = " ^ r else r ^ " = " ^ l in
         let outer = Random.State.int rng 10 < 3 in
         let guard =
           if outer && t.name = "condition" && Random.State.int rng 10 < 6
           then [ alias ^ ".verification_status IS DISTINCT FROM 'refuted'" ]
           else []
         in
         let condition =
           if Random.State.int rng 4 = 0
           then [ random_condition rng (t, alias) 0 ]
           else []
         in
         ( text
           ^ (if outer then " LEFT JOIN " else " JOIN ")
           ^ t.name
           ^ " "
           ^ alias
           ^ " ON "
           ^ Stdlib.String.concat " AND " ((equality :: guard) @ condition)
         , left @ [ t, alias ] ))
      (first_table.name ^ " " ^ first_alias, [ first_table, first_alias ])
      (Stdlib.List.tl scans)
  in
  text, scans
;;

(* A random subquery, as a condition of WHERE: [EXISTS] over a subquery
   that is linked to the query by one equality of a column of each, or
   [IN] over a subquery that selects one column and does not speak of the
   query. Its own conditions guard its scans of [condition] most of the
   time, and test a column now and then.
   [rng] is the state of the generator, [counter] the number of the last
   table alias, and [outer] the scans of the query. Returns the condition as
   SQL. *)
let random_subquery rng counter outer =
  let from, inner = random_from rng counter (pick rng [ 1; 1; 2 ]) in
  let conditions =
    Stdlib.List.concat_map
      (fun (t, alias) ->
         (if t.name = "condition" && Random.State.int rng 10 < 7
          then [ alias ^ ".verification_status IS DISTINCT FROM 'refuted'" ]
          else [])
         @
         if Random.State.int rng 10 < 3 then [ random_condition rng (t, alias) 0 ] else [])
      inner
  in
  let pairs =
    Stdlib.List.concat_map
      (fun (ot, oa) ->
         Stdlib.List.concat_map
           (fun (oc, ok) ->
              Stdlib.List.concat_map
                (fun (it, ia) ->
                   Stdlib.List.filter_map
                     (fun (ic, ik) ->
                        match ok, ik with
                        | Integer, Integer | Text _, Text _ ->
                          Some ((ot.name, oc, it.name, ic), oa ^ "." ^ oc, ia ^ "." ^ ic)
                        | _ -> None)
                     it.columns)
                inner)
           ot.columns)
      outer
  in
  (* The references of the data model, either way round. *)
  let followed =
    Stdlib.List.filter
      (fun (names, _, _) ->
         Stdlib.List.mem
           names
           [ "condition", "patient_id", "patient", "id"
           ; "patient", "id", "condition", "patient_id"
           ; "condition_coding", "condition_id", "condition", "id"
           ; "condition", "id", "condition_coding", "condition_id"
           ])
      pairs
  in
  let _, o, i =
    if followed <> [] && Random.State.int rng 10 < 7
    then pick rng followed
    else pick rng pairs
  in
  if Random.State.bool rng
  then
    "EXISTS (SELECT 1 FROM "
    ^ from
    ^ " WHERE "
    ^ Stdlib.String.concat " AND " ((i ^ " = " ^ o) :: conditions)
    ^ ")"
  else
    o
    ^ " IN (SELECT "
    ^ i
    ^ " FROM "
    ^ from
    ^ (match conditions with
       | [] -> ""
       | cs -> " WHERE " ^ Stdlib.String.concat " AND " cs)
    ^ ")"
;;

(* The random items of SELECT: up to two columns to group by, and either
   one [COUNT(DISTINCT ...)], or one to three of [COUNT] of all rows or of a
   column, [SUM] and [AVG] of an integer column, [MIN] and [MAX] of any.
   [rng] is the state of the generator and [scans] those of the query.
   Returns the columns to group by, the aggregates, and whether the one
   aggregate is a [COUNT(DISTINCT ...)]. *)
let random_select rng scans =
  let columns =
    Stdlib.List.concat_map
      (fun (t, alias) -> Stdlib.List.map (fun (c, k) -> alias ^ "." ^ c, k) t.columns)
      scans
  in
  let integers =
    Stdlib.List.filter
      (fun (_, k) ->
         match k with
         | Integer -> true
         | Text _ -> false)
      columns
  in
  let how_many = pick rng [ 0; 0; 0; 1; 1; 2 ] in
  let keys =
    Stdlib.List.map (fun c -> Random.State.bits rng, fst c) columns
    |> Stdlib.List.sort compare
    |> Stdlib.List.filteri (fun i _ -> i < how_many)
    |> Stdlib.List.map snd
  in
  if Random.State.int rng 100 < 15
  then keys, [ "COUNT(DISTINCT " ^ fst (pick rng columns) ^ ")" ], true
  else
    ( keys
    , Stdlib.List.init
        (1 + Random.State.int rng 3)
        (fun _ ->
           match Random.State.int rng 7 with
           | 0 -> "COUNT(*)"
           | 1 -> "COUNT(" ^ fst (pick rng columns) ^ ")"
           | 2 -> "SUM(" ^ fst (pick rng integers) ^ ")"
           | 3 -> "AVG(" ^ fst (pick rng integers) ^ ")"
           | 4 | 5 -> "MIN(" ^ fst (pick rng columns) ^ ")"
           | _ -> "MAX(" ^ fst (pick rng columns) ^ ")")
    , false )
;;

(* A random query of the fragment, with what the watches need. The scans of
   [condition] are guarded in WHERE most of the time, now and then with a
   form of the validity that the check does not take, and their other
   scans are tested now and then; one query in four has a subquery, and one
   in three of those a second, each linked to the scans of FROM. The
   grain is mostly the key of a scan, sometimes another column, and now and
   then an alias that FROM does not bind.
   [rng] is the state of the generator. Returns the case. *)
let random_query rng =
  let counter = ref 0 in
  let from, scans = random_from rng counter (pick rng [ 1; 2; 2; 3; 3 ]) in
  let guards =
    Stdlib.List.filter_map
      (fun (t, alias) ->
         if t.name = "condition" && Random.State.int rng 10 < 7
         then
           Some
             (if Random.State.int rng 10 < 9
              then alias ^ ".verification_status IS DISTINCT FROM 'refuted'"
              else alias ^ ".verification_status <> 'refuted'")
         else None)
      scans
  in
  let conditions =
    Stdlib.List.filter_map
      (fun s ->
         if Random.State.int rng 10 < 3 then Some (random_condition rng s 0) else None)
      scans
  in
  (* Two subqueries give a semijoin directly above another. [List.init]
     makes them in order, so the text does not depend on the order in which
     OCaml evaluates the elements of a list. *)
  let subqueries =
    Stdlib.List.init
      (match Random.State.int rng 12 with
       | 0 -> 2
       | 1 | 2 -> 1
       | _ -> 0)
      (fun _ -> random_subquery rng counter scans)
  in
  let where =
    match guards @ conditions @ subqueries with
    | [] -> ""
    | cs -> " WHERE " ^ Stdlib.String.concat " AND " cs
  in
  let keys, aggregates, distinct = random_select rng scans in
  let keyed =
    Stdlib.List.filter_map
      (fun (t, alias) -> Stdlib.Option.map (fun k -> alias ^ "." ^ k) t.key)
      scans
  in
  let columns =
    Stdlib.List.concat_map
      (fun (t, alias) -> Stdlib.List.map (fun (c, _) -> alias ^ "." ^ c) t.columns)
      scans
  in
  let roll = Random.State.int rng 20 in
  let grain =
    if roll < 15 && keyed <> []
    then pick rng keyed
    else if roll < 19
    then pick rng columns
    else "o.id"
  in
  let group =
    match keys with
    | [] -> ""
    | ks -> " GROUP BY " ^ Stdlib.String.concat ", " ks
  in
  let grouped = grain :: Stdlib.List.filter (fun k -> k <> grain) keys in
  { text =
      "SELECT "
      ^ Stdlib.String.concat ", " (keys @ aggregates)
      ^ " FROM "
      ^ from
      ^ where
      ^ group
  ; grain
  ; body =
      (if distinct
       then None
       else
         Some
           ("SELECT "
            ^ Stdlib.String.concat ", " grouped
            ^ ", COUNT(*) FROM "
            ^ from
            ^ where
            ^ " GROUP BY "
            ^ Stdlib.String.concat ", " grouped))
  ; idempotent =
      (not distinct)
      && Stdlib.List.for_all
           (fun g ->
              Stdlib.String.starts_with ~prefix:"MIN(" g
              || Stdlib.String.starts_with ~prefix:"MAX(" g)
           aggregates
  }
;;

(* Empties the tables and fills them with rows, each value a parameter of
   the statement.
   [connection] is the connection and [rows] the rows of each table, by
   name. Returns nothing. *)
let load (connection : Postgresql.connection) rows =
  Stdlib.List.iter
    (fun t ->
       ignore
         (connection#exec
            ~expect:[ Postgresql.Command_ok ]
            (Printf.sprintf "TRUNCATE %s.%s" schema t.name)))
    tables;
  Stdlib.List.iter
    (fun (name, cells) ->
       let t = Stdlib.List.find (fun t -> t.name = name) tables in
       let statement =
         Printf.sprintf
           "INSERT INTO %s.%s (%s) VALUES (%s)"
           schema
           name
           (Stdlib.String.concat ", " (Stdlib.List.map fst t.columns))
           (Stdlib.String.concat
              ", "
              (Stdlib.List.mapi (fun i _ -> "$" ^ string_of_int (i + 1)) t.columns))
       in
       Stdlib.List.iter
         (fun row ->
            ignore
              (connection#exec
                 ~expect:[ Postgresql.Command_ok ]
                 ~params:
                   (Array.of_list
                      (Stdlib.List.map (Stdlib.Option.value ~default:Postgresql.null) row))
                 statement))
         cells)
    rows
;;

(* What PostgreSQL returns for a text, as a bag. A value is written in a
   form that the semantics' values are written in too: a number as [n:]
   and itself times 10^10, rounded half up, so that an [AVG], which
   PostgreSQL gives to 16 places and the semantics as a fraction, is
   compared to 10 places; a text as [t:] and itself; [NULL] as NULL. The
   kind of a column is the type that PostgreSQL gives it.
   [connection] is the connection and [text] the query. Returns [Ok] of the
   rows, each the list of its values, sorted, or [Error] of the message of
   PostgreSQL. *)
let postgres_bag (connection : Postgresql.connection) text =
  let result = connection#exec text in
  match result#status with
  | Postgresql.Tuples_ok ->
    Ok
      (Stdlib.List.sort
         compare
         (Stdlib.List.init result#ntuples (fun i ->
            Stdlib.List.init result#nfields (fun j ->
              if result#getisnull i j
              then "NULL"
              else (
                let v = result#getvalue i j in
                match result#ftype j with
                | Postgresql.INT2 | Postgresql.INT4 | Postgresql.INT8 ->
                  "n:" ^ string_of_int (int_of_string v * 10_000_000_000)
                | Postgresql.NUMERIC ->
                  let whole, fraction =
                    match Stdlib.String.index_opt v '.' with
                    | None -> v, ""
                    | Some k ->
                      ( Stdlib.String.sub v 0 k
                      , Stdlib.String.sub v (k + 1) (Stdlib.String.length v - k - 1) )
                  in
                  let padded = fraction ^ Stdlib.String.make 11 '0' in
                  "n:"
                  ^ string_of_int
                      ((int_of_string whole * 10_000_000_000)
                       + int_of_string (Stdlib.String.sub padded 0 10)
                       + if padded.[10] >= '5' then 1 else 0)
                | _ -> "t:" ^ v)))))
  | _ -> Error (Stdlib.String.trim result#error)
;;

(* What the semantics gives for a text, as a bag, its values written as
   [postgres_bag] writes them. A number is not negative here, so rounding
   half up is rounding away from zero.
   [interpretation] is that of the tables, [database] the database of the
   semantics, and [text] the query. Returns [Ok] of the rows, each the list
   of its values, as many times as its count, sorted, or [Error] of why
   elaboration did not take the text. *)
let model_bag interpretation database text =
  match Elaboration.elaborate ~interpretation text with
  | Error f -> Error f.Elaboration.message
  | Ok e ->
    Ok
      (Stdlib.List.sort
         compare
         (Stdlib.List.concat_map
            (fun (t, count) ->
               let row =
                 Stdlib.List.map
                   (fun (_, v) ->
                      match v with
                      | Value.Null -> "NULL"
                      | Value.Text s -> "t:" ^ Command.ocaml_string s
                      | Value.Truth b -> "b:" ^ string_of_bool b
                      | Value.Number (Rational.Fast.Coq_introduction (n, d)) ->
                        let numerator =
                          match n with
                          | Bin.Signed.Zero -> 0
                          | Bin.Signed.Positive m -> magnitude m
                          | Bin.Signed.Negative m -> -magnitude m
                        in
                        let denominator = magnitude d in
                        "n:"
                        ^ string_of_int
                            (((2 * numerator * 10_000_000_000) + denominator)
                             / (2 * denominator)))
                   t
               in
               match count with
               | Nat0.Fast.Zero -> []
               | Nat0.Fast.Positive m -> Stdlib.List.init (magnitude m) (fun _ -> row))
            (Oracle.run database e)))
;;

(* The names that the summary counts in an expression, to show how often
   the queries reach each part of the algebra: each operator, as
   [operator Join]; each operator with the one directly under it, as
   [pair SemiJoin > Join], one for each side of a join; and each aggregator,
   as [aggregator Count].
   [above] is the operator directly above [e], [None] at the top, and [e]
   the expression. Returns the names, each as often as it occurs. *)
let rec coverage above e =
  let operator, under, aggregators =
    match e with
    | Expression.Scan _ -> "Scan", [], []
    | Expression.Filter (_, a) -> "Filter", [ a ], []
    | Expression.Join (_, _, a, b) -> "Join", [ a; b ], []
    | Expression.Aggregate (_, gs, a) -> "Aggregate", [ a ], gs
    | Expression.Project (_, a) -> "Project", [ a ], []
    | Expression.Distinct a -> "Distinct", [ a ], []
    | Expression.SemiJoin (_, _, a, b) -> "SemiJoin", [ a; b ], []
    | Expression.LeftJoin (_, _, a, b) -> "LeftJoin", [ a; b ], []
  in
  (("operator " ^ operator)
   ::
   (match above with
    | Some o -> [ "pair " ^ o ^ " > " ^ operator ]
    | None -> []))
  @ Stdlib.List.map
      (fun g ->
         "aggregator "
         ^
         match g with
         | Aggregator.Count -> "Count"
         | Aggregator.CountOf _ -> "CountOf"
         | Aggregator.Sum _ -> "Sum"
         | Aggregator.Average _ -> "Average"
         | Aggregator.Minimum _ -> "Minimum"
         | Aggregator.Maximum _ -> "Maximum")
      aggregators
  @ Stdlib.List.concat_map (coverage (Some operator)) under
;;

let () =
  match Array.to_list Sys.argv with
  | [ _
    ; "--seed"
    ; seed
    ; "--rounds"
    ; rounds
    ; "--queries"
    ; queries
    ; "--signature"
    ; signature_path
    ; "--interpretation"
    ; interpretation_path
    ] ->
    (match Declaration.read signature_path, Interpretation.read interpretation_path with
     | Error message, _ | _, Error message ->
       prerr_endline ("comparison: " ^ message);
       exit 2
     | Ok signature, Ok interpretation ->
       let rng = Random.State.make [| int_of_string seed |] in
       (* The queries name their tables without the namespace, as they
          would through [clearwater run]. *)
       let connection =
         new Postgresql.connection ~options:("-c search_path=" ^ schema) ()
       in
       Stdlib.List.iter
         (fun statement ->
            ignore (connection#exec ~expect:[ Postgresql.Command_ok ] statement))
         ([ "SET client_min_messages = warning"
          ; Printf.sprintf "DROP SCHEMA IF EXISTS %s CASCADE" schema
          ; Printf.sprintf "CREATE SCHEMA %s" schema
          ]
          @ Stdlib.List.map
              (fun t ->
                 Printf.sprintf
                   "CREATE TABLE %s.%s (%s%s)"
                   schema
                   t.name
                   (Stdlib.String.concat
                      ", "
                      (Stdlib.List.map
                         (fun (c, k) ->
                            match k with
                            | Integer -> c ^ " integer"
                            | Text _ -> c ^ " text COLLATE \"C\"")
                         t.columns))
                   (match t.key with
                    | Some k -> ", PRIMARY KEY (" ^ k ^ ")"
                    | None -> ""))
              tables);
       print_endline
         ("PostgreSQL "
          ^ (connection#exec ~expect:[ Postgresql.Tuples_ok ] "SHOW server_version")
              #getvalue
              0
              0);
       let occurrences = Hashtbl.create 128 in
       let compared = ref 0 in
       let accepted = ref 0 in
       let rejected = ref 0 in
       let invalid_watched = ref 0 in
       let keys_watched = ref 0 in
       let problems = ref 0 in
       for round = 1 to int_of_string rounds do
         let rows, invalid = random_rows rng in
         let cases =
           Stdlib.List.init (int_of_string queries) (fun _ -> random_query rng)
         in
         (* Each query is counted once, whatever rows it then runs on. *)
         Stdlib.List.iter
           (fun c ->
              match Elaboration.elaborate ~interpretation c.text with
              | Ok e ->
                Stdlib.List.iter
                  (fun name ->
                     Hashtbl.replace
                       occurrences
                       name
                       (1
                        + Stdlib.Option.value
                            ~default:0
                            (Hashtbl.find_opt occurrences name)))
                  (coverage None e)
              | Error _ -> ())
           cases;
         let verdicts =
           Stdlib.List.map
             (fun c ->
                match Command.read_grain c.grain with
                | None -> false
                | Some g ->
                  Command.check ~interpretation signature g c.text = Command.Accepted)
             cases
         in
         (* The rows with the invalid records, and what PostgreSQL gave for each
            accepted query on the rows without them. *)
         let more =
           Stdlib.List.map
             (fun (name, cells) ->
                if name = "condition" then name, cells @ invalid else name, cells)
             rows
         in
         let before = Hashtbl.create 64 in
         Stdlib.List.iter
           (fun (state, cells) ->
              load connection cells;
              let relations =
                Stdlib.List.map
                  (fun t ->
                     ( t.name
                     , Oracle.relation
                         (Stdlib.List.map
                            (fun row ->
                               Stdlib.List.map2
                                 (fun (c, k) cell ->
                                    ( ( Elaboration.ascii_string t.name
                                      , Elaboration.ascii_string c )
                                    , match cell, k with
                                      | None, _ -> Value.Null
                                      | Some s, Integer ->
                                        Value.Number
                                          (Rational.Fast.Coq_convert.Coq_from.Coq_bin
                                           .signed
                                             (Elaboration.integer (int_of_string s)))
                                      | Some s, Text _ ->
                                        Value.Text (Elaboration.ascii_string s) ))
                                 t.columns
                                 row)
                            (Stdlib.List.assoc t.name cells)) ))
                  tables
              in
              let database r =
                match Stdlib.List.assoc_opt (Command.ocaml_string r) relations with
                | Some m -> m
                | None -> Oracle.relation []
              in
              Stdlib.List.iteri
                (fun i (c, admitted) ->
                   let where =
                     Printf.sprintf
                       "round %d, %s: %s [grain %s]"
                       round
                       state
                       c.text
                       c.grain
                   in
                   match
                     ( postgres_bag connection c.text
                     , model_bag interpretation database c.text )
                   with
                   | Error message, _ ->
                     incr problems;
                     print_endline ("PostgreSQL refused, " ^ where ^ "\n  " ^ message)
                   | _, Error message ->
                     incr problems;
                     print_endline ("elaboration refused, " ^ where ^ "\n  " ^ message)
                   | Ok p, Ok m ->
                     incr compared;
                     if p <> m
                     then (
                       incr problems;
                       print_endline
                         ("difference, "
                          ^ where
                          ^ "\n  PostgreSQL: "
                          ^ Stdlib.String.concat
                              " | "
                              (Stdlib.List.map (Stdlib.String.concat ", ") p)
                          ^ "\n  semantics:  "
                          ^ Stdlib.String.concat
                              " | "
                              (Stdlib.List.map (Stdlib.String.concat ", ") m)));
                     if admitted && state = "without invalid records"
                     then (
                       incr accepted;
                       Hashtbl.replace before i p;
                       match c.body with
                       | Some body when not c.idempotent ->
                         (match postgres_bag connection body with
                          | Error message ->
                            incr problems;
                            print_endline
                              ("PostgreSQL refused the body, " ^ where ^ "\n  " ^ message)
                          | Ok groups ->
                            incr keys_watched;
                            if
                              Stdlib.List.exists
                                (fun g ->
                                   Stdlib.List.nth g (Stdlib.List.length g - 1)
                                   <> "n:" ^ string_of_int 10_000_000_000)
                                groups
                            then (
                              incr problems;
                              print_endline ("a key of the grain counted twice, " ^ where)))
                       | _ -> ())
                     else if (not admitted) && state = "without invalid records"
                     then incr rejected
                     else if admitted
                     then (
                       incr invalid_watched;
                       match Hashtbl.find_opt before i with
                       | Some q when q <> p ->
                         incr problems;
                         print_endline ("invalid records changed the result, " ^ where)
                       | _ -> ()))
                (Stdlib.List.combine cases verdicts))
           [ "without invalid records", rows; "with invalid records", more ]
       done;
       (* Sorted by name, so that two runs of one seed print the same. *)
       print_endline "how often each part of the algebra occurs in the queries:";
       Hashtbl.fold (fun name n l -> (name, n) :: l) occurrences []
       |> Stdlib.List.sort compare
       |> Stdlib.List.iter (fun (name, n) -> Printf.printf "  %s: %d\n" name n);
       Printf.printf
         "compared %d results: %d queries accepted, %d rejected; invalid records watched \
          %d times, keys %d times; %d problems\n"
         !compared
         !accepted
         !rejected
         !invalid_watched
         !keys_watched
         !problems;
       connection#finish;
       exit (if !problems = 0 then 0 else 1))
  | _ ->
    prerr_endline
      "usage: comparison --seed N --rounds N --queries N --signature FILE \
       --interpretation FILE";
    exit 2
;;

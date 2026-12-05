(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The check of one query against a signature and a grain, from the text of
   the query to a verdict. A query is accepted only when it is elaborated and
   the extracted check finds no obstruction in it; whatever is not shown to
   be safe is rejected, a query outside the fragment included. The query is
   never rewritten. *)

(* [Clearwater] has a [List] and a [String] of its own, which [open
   Clearwater] puts in front of OCaml's, so OCaml's are written [Stdlib.List]
   and [Stdlib.String]. *)
open Clearwater

(* The outcome of a check. [Rejected] carries every reason, one sentence
   each, in the order in which they occur in the query. *)
type verdict =
  | Accepted
  | Rejected of string list

(* An extracted string as the OCaml string it spells, the reverse of
   [Elaboration.ascii_string].
   [s] is the [Ascii.String]. Returns the OCaml string. *)
let ocaml_string s =
  let code (Byte.Coq_introduction (b7, b6, b5, b4, b3, b2, b1, b0)) =
    Stdlib.List.fold_left
      (fun n b -> (2 * n) + if b = Bit.One then 1 else 0)
      0
      [ b7; b6; b5; b4; b3; b2; b1; b0 ]
  in
  Ascii.String.Coq_convert.Coq_into.list s
  |> Stdlib.List.map (fun a -> Char.chr (code (Ascii.Coq_convert.Coq_into.byte a)))
  |> Stdlib.List.to_seq
  |> Stdlib.String.of_seq
;;

(* The grain as the command line gives it, [ALIAS.COLUMN], as the attribute
   that the check reads. The text is taken as written, as the query is: the
   parser of PostgreSQL folds an unquoted name of the query to lower case, so
   a grain in capitals names no attribute of it.
   [text] is the grain. Returns [Some] of the attribute, or [None] when
   [text] is not one alias and one column, both not empty, joined by one
   dot. *)
let read_grain text =
  match Stdlib.String.split_on_char '.' text with
  | [ alias; column ] when alias <> "" && column <> "" ->
    Some (Elaboration.ascii_string alias, Elaboration.ascii_string column)
  | _ -> None
;;

(* What an obstruction means, in the words of SQL. A filter directly above a
   scan is where elaboration puts the conditions that speak of that scan's
   alias alone: those of [WHERE] and of the [ON] of an inner join, and for
   the right side of a left join those of its [ON] only, since a condition
   of [WHERE] on that side stays above the join. An obstruction does not say
   on which side of a join its scan is, so a missing guard names both
   places, the second as the exception, so that a validity already written
   in [WHERE] is not read as being in its place.
   [obstruction] is the obstruction. Returns one sentence, which names the
   relation, its alias and its columns as the query writes them. *)
let describe obstruction =
  match obstruction with
  | Admissibility.Obstruction.Guard (Noninterference.Obstruction.UnguardedScan (r, a)) ->
    Printf.sprintf
      "%s as %s: its validity, written on %s, must be a condition of WHERE; when %s is \
       on the right side of a LEFT JOIN, of that join's ON instead"
      (ocaml_string r)
      (ocaml_string a)
      (ocaml_string a)
      (ocaml_string a)
  | Admissibility.Obstruction.Guard (Noninterference.Obstruction.UndeclaredRelation r) ->
    Printf.sprintf "%s: the signature declares no such relation" (ocaml_string r)
  | Admissibility.Obstruction.UnkeyedJoin (a, c) ->
    Printf.sprintf
      "%s.%s is not a key of its side of a JOIN, so a row of the grain can meet several \
       rows there and be counted more than once"
      (ocaml_string a)
      (ocaml_string c)
  | Admissibility.Obstruction.UnkeyedBody ->
    "the grain and the columns of GROUP BY hold no key of the rows counted, so a row of \
     the grain can be counted more than once"
  | Admissibility.Obstruction.UnseparatedJoin ((a1, c1), (a2, c2)) ->
    Printf.sprintf
      "the JOIN on %s.%s = %s.%s does not keep its two sides apart"
      (ocaml_string a1)
      (ocaml_string c1)
      (ocaml_string a2)
      (ocaml_string c2)
  | Admissibility.Obstruction.AbsentGrain (a, c) ->
    Printf.sprintf
      "the grain %s.%s is not a column of FROM"
      (ocaml_string a)
      (ocaml_string c)
  | Admissibility.Obstruction.UnaggregatedQuery -> "the query does not aggregate"
;;

(* The verdict on a query.
   [interpretation] says which relation each table of the query holds, if
   one is given; [signature] is the signature that the query is checked
   against, [grain] the attribute that one counted row stands for, and
   [text] the query in SQL. Returns [Accepted], or [Rejected] of why the
   query was not elaborated, with the byte offset of the part at fault where
   it is known, or of every obstruction that the check found. *)
let check ?interpretation signature grain text =
  match Elaboration.elaborate ?interpretation text with
  | Error { Elaboration.message; location = None } -> Rejected [ message ]
  | Error { Elaboration.message; location = Some n } ->
    Rejected [ Printf.sprintf "%s (at byte %d)" message n ]
  | Ok expression ->
    (match Admissibility.check signature grain expression with
     | [] -> Accepted
     | obstructions -> Rejected (Stdlib.List.map describe obstructions))
;;

(* What PostgreSQL returned for a query: the names of its columns, and its
   rows, each value as the text in which PostgreSQL writes it, [None] for
   [NULL]. *)
type result_set =
  { columns : string list
  ; rows : string option list list
  }

(* The longest that one query may run, in the form of PostgreSQL's setting
   of the same name. *)
let statement_timeout = "30s"

(* The verdict on a query and, when it is accepted, what PostgreSQL returns
   for it. A rejected query is not run. An accepted one runs as it came in,
   on a connection that libpq makes from its environment ([PGHOST],
   [PGDATABASE], [~/.pgpass], ...), so that no file of this program holds a
   password. Three settings go with the connection rather than into the
   text: the namespace of the interpretation as the search path, so that
   the tables of the query are the ones that it names; every transaction
   read-only; and [statement_timeout]. libpq runs every statement of a text
   that holds several; elaboration takes exactly one, so an accepted text
   is one [SELECT].
   [signature], [interpretation], [grain] and [text] are as for [check].
   Returns the verdict, with [None] when the query was rejected, or with
   [Some] of the result set, or of the message of PostgreSQL when the
   connection or the query failed. *)
let run signature interpretation grain text =
  match check ~interpretation signature grain text with
  | Rejected _ as verdict -> verdict, None
  | Accepted ->
    let outcome =
      try
        let connection =
          new Postgresql.connection
            ~options:
              (Printf.sprintf
                 "-c search_path=%s -c default_transaction_read_only=on -c \
                  statement_timeout=%s"
                 interpretation.Interpretation.namespace
                 statement_timeout)
            ()
        in
        Fun.protect
          ~finally:(fun () -> connection#finish)
          (fun () ->
             let result = connection#exec ~expect:[ Postgresql.Tuples_ok ] text in
             let width = result#nfields in
             Ok
               { columns = Stdlib.List.init width result#fname
               ; rows =
                   Stdlib.List.init result#ntuples (fun i ->
                     Stdlib.List.init width (fun j ->
                       if result#getisnull i j then None else Some (result#getvalue i j)))
               })
      with
      | Postgresql.Error e -> Error (Postgresql.string_of_error e)
    in
    Accepted, Some outcome
;;

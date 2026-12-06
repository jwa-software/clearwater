(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The corpus of the evaluation, without a model: what the check says of
   hand-written queries, and what those queries would return. Each question
   has a right query, controls, which are right queries of other forms, and
   wrong queries, each with the errors that it carries and the reasons for
   which the check is to reject it. Every query goes to [Command.check], and
   its verdict is compared with what is expected: a right query and a
   control accepted, a wrong one rejected for exactly the reasons written,
   in their order. Every query also runs on the data, outside the check and
   for the measurement only: a control must give the number of the right
   query, and a wrong one shows how far its number is from it, which is
   what the check keeps out. Whatever is not as expected is a surprise, and
   then the exit status is 1.

   The output depends on the questions and the data alone, so two runs on
   one database print the same; the time that the check takes is measured
   where a model writes the queries, not here.

   The database is the one that libpq's environment names ([PGHOST],
   [PGDATABASE], [~/.pgpass], ...), on the settings of [Command.run]: the
   namespace of the interpretation as the search path, every transaction
   read-only, and its timeout. *)

open Clearwater_trusted

(* A wrong query of a question: its text; the errors that it carries,
   [link], a filter through a link that is one-to-many, and [validity], a
   relation whose invalid records it keeps; and the reasons, worded as
   [Command.check] words them, for which the check is to reject it. *)
type wrong =
  { query : string
  ; errors : string list
  ; obstructions : string list
  }

(* A question of the corpus: the [question] as a person would ask it, the
   [grain] that it counts by, the [right] query, which the check is to
   accept, the [controls], and the [wrong] queries. *)
type question =
  { question : string
  ; grain : string
  ; right : string
  ; controls : string list
  ; wrong : wrong list
  }

(* The questions of a file of JSON: a list of objects with the fields of
   [question], each of its [wrong] an object with the fields of [wrong].
   [path] is the file. Returns [Ok] of the questions, or [Error] of why the
   file was not read. *)
let read_questions path =
  try
    let json = Yojson.Safe.from_file path in
    (* Opened only here: it has a function [path] of its own. *)
    let open Yojson.Safe.Util in
    Ok
      (json
       |> to_list
       |> List.map (fun q ->
         { question = member "question" q |> to_string
         ; grain = member "grain" q |> to_string
         ; right = member "right" q |> to_string
         ; controls = member "controls" q |> to_list |> List.map to_string
         ; wrong =
             member "wrong" q
             |> to_list
             |> List.map (fun w ->
               let errors = member "errors" w |> to_list |> List.map to_string in
               if
                 errors = []
                 || List.exists (fun e -> e <> "link" && e <> "validity") errors
               then failwith "the errors of a wrong query are link, validity or both";
               { query = member "query" w |> to_string
               ; errors
               ; obstructions = member "obstructions" w |> to_list |> List.map to_string
               })
         }))
  with
  | Yojson.Json_error message | Failure message | Yojson.Safe.Util.Type_error (message, _)
    -> Error (path ^ ": " ^ message)
  | Sys_error message -> Error message
;;

(* The one value that a query returns on the data.
   [connection] is the connection and [text] the query. Returns [Ok] of the
   value as PostgreSQL writes it, NULL for [NULL], or [Error] of why there
   is none: PostgreSQL's message, or a result that is not one row of one
   column. *)
let number (connection : Postgresql.connection) text =
  let result = connection#exec text in
  match result#status with
  | Postgresql.Tuples_ok when result#ntuples = 1 && result#nfields = 1 ->
    Ok (if result#getisnull 0 0 then "NULL" else result#getvalue 0 0)
  | Postgresql.Tuples_ok ->
    Error
      (Printf.sprintf
         "%d rows of %d columns, not one value"
         result#ntuples
         result#nfields)
  | _ -> Error (String.trim result#error)
;;

let () =
  match Array.to_list Sys.argv with
  | [ _
    ; "--signature"
    ; signature_path
    ; "--interpretation"
    ; interpretation_path
    ; "--questions"
    ; questions_path
    ] ->
    (match
       ( Declaration.read signature_path
       , Interpretation.read interpretation_path
       , read_questions questions_path )
     with
     | Error message, _, _ | _, Error message, _ | _, _, Error message ->
       prerr_endline ("corpus: " ^ message);
       exit 2
     | Ok signature, Ok interpretation, Ok questions ->
       let connection =
         new Postgresql.connection
           ~options:
             (Printf.sprintf
                "-c search_path=%s -c default_transaction_read_only=on -c \
                 statement_timeout=%s"
                interpretation.Interpretation.namespace
                Command.statement_timeout)
           ()
       in
       print_endline
         ("PostgreSQL "
          ^ (connection#exec ~expect:[ Postgresql.Tuples_ok ] "SHOW server_version")
              #getvalue
              0
              0);
       let right_queries = ref 0 in
       let accepted = ref 0 in
       let wrong_queries = ref 0 in
       let rejected = ref 0 in
       let unchanged = ref 0 in
       let surprises = ref 0 in
       List.iteri
         (fun n q ->
            Printf.printf "question %d: %s [grain %s]\n" (n + 1) q.question q.grain;
            match Command.read_grain q.grain with
            | None ->
              incr surprises;
              print_endline "  a surprise: the grain is not an alias and a column"
            | Some grain ->
              let right_number = number connection q.right in
              (* The right query first, then each control, whose number must
                 be the right query's. *)
              List.iteri
                (fun k text ->
                   incr right_queries;
                   let label = if k = 0 then "right" else Printf.sprintf "control %d" k in
                   let value = number connection text in
                   match Command.check ~interpretation signature grain text, value with
                   | Command.Accepted, Ok v when k = 0 || value = right_number ->
                     incr accepted;
                     Printf.printf "  %s: accepted, %s\n" label v
                   | Command.Accepted, Ok v ->
                     incr accepted;
                     incr surprises;
                     Printf.printf
                       "  %s: accepted, %s -- a surprise: the right query gives %s\n"
                       label
                       v
                       (match right_number with
                        | Ok r -> r
                        | Error _ -> "no number")
                   | Command.Accepted, Error message ->
                     incr accepted;
                     incr surprises;
                     Printf.printf
                       "  %s: accepted, no number -- a surprise: %s\n"
                       label
                       message
                   | Command.Rejected reasons, _ ->
                     incr surprises;
                     Printf.printf "  %s: rejected -- a surprise\n" label;
                     List.iter (fun r -> print_endline ("    " ^ r)) reasons)
                (q.right :: q.controls);
              List.iteri
                (fun k w ->
                   incr wrong_queries;
                   let label =
                     Printf.sprintf "wrong %d (%s)" (k + 1) (String.concat ", " w.errors)
                   in
                   match Command.check ~interpretation signature grain w.query with
                   | Command.Accepted ->
                     incr surprises;
                     Printf.printf "  %s: accepted -- a surprise\n" label
                   | Command.Rejected reasons when reasons <> w.obstructions ->
                     incr surprises;
                     Printf.printf "  %s: rejected, not as expected -- a surprise\n" label;
                     List.iter
                       (fun r -> print_endline ("    expected: " ^ r))
                       w.obstructions;
                     List.iter (fun r -> print_endline ("    found: " ^ r)) reasons
                   | Command.Rejected _ ->
                     incr rejected;
                     (* What the check keeps out: how far the number of the
                        wrong query is from the right one. *)
                     (match number connection w.query, right_number with
                      | Ok v, Ok r ->
                        if v = r then incr unchanged;
                        Printf.printf
                          "  %s: rejected as expected; it gives %s, %s\n"
                          label
                          v
                          (match int_of_string_opt v, int_of_string_opt r with
                           | Some a, Some b when a > b ->
                             Printf.sprintf "%d more than the right query" (a - b)
                           | Some a, Some b when a < b ->
                             Printf.sprintf "%d fewer than the right query" (b - a)
                           | _ when v = r -> "as the right query does"
                           | _ -> "where the right query gives " ^ r)
                      | Error message, _ ->
                        incr surprises;
                        Printf.printf
                          "  %s: rejected as expected, no number -- a surprise: %s\n"
                          label
                          message
                      | Ok v, Error _ ->
                        Printf.printf
                          "  %s: rejected as expected; it gives %s, the right query none\n"
                          label
                          v))
                q.wrong)
         questions;
       Printf.printf
         "%d questions: %d of %d right queries and controls accepted, %d of %d wrong \
          queries rejected as expected, %d of these giving the right number all the \
          same; %d surprises\n"
         (List.length questions)
         !accepted
         !right_queries
         !rejected
         !wrong_queries
         !unchanged
         !surprises;
       connection#finish;
       exit (if !surprises = 0 then 0 else 1))
  | _ ->
    prerr_endline "usage: corpus --signature FILE --interpretation FILE --questions FILE";
    exit 2
;;

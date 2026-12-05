(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The command line:

     clearwater check --signature FILE [--interpretation FILE] --grain ALIAS.COLUMN [QUERY]
     clearwater run --signature FILE --interpretation FILE --grain ALIAS.COLUMN
       [--exempt REASON] [QUERY]
     clearwater mcp --signature FILE --interpretation FILE

   [check] gives the verdict on the query; [run] gives it too and, when the
   query is accepted, runs it on PostgreSQL and prints its rows. With
   [--exempt], a person lets a rejected query run once, for the reason
   given ([Exemption]). [mcp] serves [run] to a model over the standard
   input and output ([Mcp]) until the input closes, and then exits with 0.
   The lines that [run] prints are those of [Command.report]. The signature
   is read from the file after [--signature], the interpretation from the
   one after [--interpretation];
   the grain is the attribute that one counted row stands for, written with
   an alias of the query; the query is [QUERY], or the standard input when
   [QUERY] is left out, so that a query of several lines can be piped in.
   The verdict goes to the standard output and the exit status says it too:
   0 accepted, 1 rejected, 2 when the command, the grain, the signature, the
   interpretation or the exemption could not be used, 3 when PostgreSQL did
   not run a query that was to run, 4 rejected and run on an exemption, so
   that a script can tell a rejected query from a broken call, and a result
   that the check vouches for from one that a person does. After the
   reasons of a rejected query that runs, a line names the exemption and
   its reason. The rows of [run] follow: a line of the names of the
   columns, then a line for each row, the values apart by tabs and [NULL]
   written as NULL; a value that holds a tab or a line break is printed as
   it is. *)

(* The lines printed when the arguments are not of the forms above. *)
let usage =
  Stdlib.String.concat
    "\n"
    [ "usage: clearwater check --signature FILE [--interpretation FILE] --grain \
       ALIAS.COLUMN [QUERY]"
    ; "       clearwater run --signature FILE --interpretation FILE --grain ALIAS.COLUMN \
       [--exempt REASON] [QUERY]"
    ; "       clearwater mcp --signature FILE --interpretation FILE"
    ]
;;

(* Runs the command line.
   [arguments] are the arguments of the program, its own name first, as
   [Sys.argv] holds them. Returns the exit status. *)
let main arguments =
  (* [check]: [path] is the signature, [interpretation_path] the
     interpretation if one is given, [text] the grain and [query] the
     query. Returns the exit status. *)
  let check_query path interpretation_path text query =
    match Command.read_grain text with
    | None ->
      prerr_endline ("clearwater: the grain " ^ text ^ " is not of the form ALIAS.COLUMN");
      2
    | Some grain ->
      (match Declaration.read path with
       | Error message ->
         prerr_endline ("clearwater: the signature " ^ path ^ " was not read: " ^ message);
         2
       | Ok signature ->
         let interpretation =
           match interpretation_path with
           | None -> Ok None
           | Some p ->
             (match Interpretation.read p with
              | Ok i -> Ok (Some i)
              | Error message ->
                Error ("the interpretation " ^ p ^ " was not read: " ^ message))
         in
         (match interpretation with
          | Error message ->
            prerr_endline ("clearwater: " ^ message);
            2
          | Ok interpretation ->
            (match Command.check ?interpretation signature grain query with
             | Command.Accepted ->
               print_endline "accepted";
               0
             | Command.Rejected reasons ->
               print_endline "rejected";
               List.iter (fun reason -> print_endline ("  " ^ reason)) reasons;
               1)))
  in
  (* [run]: [path] is the signature, [interpretation_path] the
     interpretation, [text] the grain, [reason] the value of [--exempt] if
     it is given, and [query] the query. Returns the exit status. *)
  let run_query path interpretation_path text reason query =
    match Command.read_grain text with
    | None ->
      prerr_endline ("clearwater: the grain " ^ text ^ " is not of the form ALIAS.COLUMN");
      2
    | Some grain ->
      let exemption =
        match reason with
        | None -> Ok None
        | Some r -> Result.map Option.some (Exemption.from_flag r)
      in
      (match
         Declaration.read path, Interpretation.read interpretation_path, exemption
       with
       | Error message, _, _ ->
         prerr_endline ("clearwater: the signature " ^ path ^ " was not read: " ^ message);
         2
       | _, Error message, _ ->
         prerr_endline
           ("clearwater: the interpretation "
            ^ interpretation_path
            ^ " was not read: "
            ^ message);
         2
       | _, _, Error message ->
         prerr_endline ("clearwater: " ^ message);
         2
       | Ok signature, Ok interpretation, Ok exemption ->
         let verdict, outcome =
           Command.run ?exemption signature interpretation grain query
         in
         List.iter print_endline (Command.report ?exemption verdict outcome);
         (match verdict, outcome with
          | Command.Rejected _, None -> 1
          | _, Some (Ok _) -> if verdict = Command.Accepted then 0 else 4
          | _, Some (Error message) ->
            prerr_endline ("clearwater: PostgreSQL did not run the query: " ^ message);
            3
          (* [Command.run] gives an outcome for every accepted query. *)
          | Command.Accepted, None -> 3))
  in
  match Array.to_list arguments with
  | [ _; "check"; "--signature"; path; "--grain"; text ] ->
    check_query path None text (In_channel.input_all stdin)
  | [ _; "check"; "--signature"; path; "--grain"; text; query ] ->
    check_query path None text query
  | [ _; "check"; "--signature"; path; "--interpretation"; i; "--grain"; text ] ->
    check_query path (Some i) text (In_channel.input_all stdin)
  | [ _; "check"; "--signature"; path; "--interpretation"; i; "--grain"; text; query ] ->
    check_query path (Some i) text query
  | [ _; "run"; "--signature"; path; "--interpretation"; i; "--grain"; text ] ->
    run_query path i text None (In_channel.input_all stdin)
  | [ _; "run"; "--signature"; path; "--interpretation"; i; "--grain"; text; query ] ->
    run_query path i text None query
  | [ _
    ; "run"
    ; "--signature"
    ; path
    ; "--interpretation"
    ; i
    ; "--grain"
    ; text
    ; "--exempt"
    ; reason
    ] -> run_query path i text (Some reason) (In_channel.input_all stdin)
  | [ _
    ; "run"
    ; "--signature"
    ; path
    ; "--interpretation"
    ; i
    ; "--grain"
    ; text
    ; "--exempt"
    ; reason
    ; query
    ] -> run_query path i text (Some reason) query
  | [ _; "mcp"; "--signature"; path; "--interpretation"; i ] ->
    (match Declaration.read path, Interpretation.read i with
     | Error message, _ ->
       prerr_endline ("clearwater: the signature " ^ path ^ " was not read: " ^ message);
       2
     | _, Error message ->
       prerr_endline ("clearwater: the interpretation " ^ i ^ " was not read: " ^ message);
       2
     | Ok signature, Ok interpretation ->
       Mcp.serve signature interpretation;
       0)
  | _ ->
    prerr_endline usage;
    2
;;

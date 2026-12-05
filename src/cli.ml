(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The command line: [clearwater check --signature FILE --grain ALIAS.COLUMN
   [QUERY]]. The signature is read from [FILE]; the grain is the attribute
   that one counted row stands for, written with an alias of the query; the
   query is [QUERY], or the standard input when [QUERY] is left out, so that
   a query of several lines can be piped in. The verdict goes to the standard
   output and the exit status says it too: 0 accepted, 1 rejected, 2 when the
   command, the grain or the signature could not be used, so that a script
   can tell a rejected query from a broken call. *)

(* The line printed when the arguments are not of the form above. *)
let usage = "usage: clearwater check --signature FILE --grain ALIAS.COLUMN [QUERY]"

(* Runs the command line.
   [arguments] are the arguments of the program, its own name first, as
   [Sys.argv] holds them. Returns the exit status. *)
let main arguments =
  let run path text query =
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
         (match Command.check signature grain query with
          | Command.Accepted ->
            print_endline "accepted";
            0
          | Command.Rejected reasons ->
            print_endline "rejected";
            List.iter (fun reason -> print_endline ("  " ^ reason)) reasons;
            1))
  in
  match Array.to_list arguments with
  | [ _; "check"; "--signature"; path; "--grain"; text ] ->
    run path text (In_channel.input_all stdin)
  | [ _; "check"; "--signature"; path; "--grain"; text; query ] -> run path text query
  | _ ->
    prerr_endline usage;
    2
;;

(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The MCP server: the other way in, beside the command line. It speaks the
   revision 2026-07-28 of the Model Context Protocol over stdio: one JSON-RPC
   message per line on the standard input, one answer per line on the
   standard output and nothing else there. That revision has no handshake:
   every request names the revision and the capabilities of the client in
   its [_meta], and the server keeps nothing from one request to the next.

   It offers one tool, [run], which does what [clearwater run] does, and
   answers with the lines of [Command.report]. A rejected query comes back
   with its obstructions, for the model to write again; that is the usual
   course, and nobody is asked anything. Only when the model, having read
   the obstructions, holds that the query is right as written, and says so
   with [ask_for_exemption], does the server put the question of an
   exemption to the person behind the client, and only to a client that
   declared that it can ask in a form. The question goes out inside the
   result, as the revision has it; the client asks the person and sends the
   same call again with the answer, which this server reads afresh. The
   reason comes from the person, never from the model: no argument of the
   tool can carry one.

   A client of an earlier revision opens with [initialize]; it is told the
   one revision spoken here, as the earlier revisions report a version they
   cannot use. *)

(* The revision of the protocol spoken here. *)
let protocol_version = "2026-07-28"

(* The declaration of the tool [run], as [tools/list] gives it. Its
   description is what the model reads about the tool. *)
let run_tool =
  `Assoc
    [ "name", `String "run"
    ; ( "description"
      , `String
          "Checks one SELECT query of PostgreSQL against the signature of the data and \
           the grain, and runs it only when the check accepts it, returning its rows. A \
           rejected query does not run and comes back with the reasons; write it again. \
           Set ask_for_exemption to true only after a rejection, when you have read the \
           reasons and hold that the query is right as written: a person is then asked \
           whether it may run once, and gives the reason." )
    ; ( "inputSchema"
      , `Assoc
          [ "type", `String "object"
          ; ( "properties"
            , `Assoc
                [ ( "query"
                  , `Assoc
                      [ "type", `String "string"
                      ; "description", `String "One SELECT statement of PostgreSQL"
                      ] )
                ; ( "grain"
                  , `Assoc
                      [ "type", `String "string"
                      ; ( "description"
                        , `String
                            "What one counted row stands for, as ALIAS.COLUMN with a \
                             table alias of the query, for example p.id" )
                      ] )
                ; ( "ask_for_exemption"
                  , `Assoc
                      [ "type", `String "boolean"
                      ; ( "description"
                        , `String
                            "Ask a person to let a rejected query run once; leave it out \
                             unless the reasons of a rejection are wrong for this query" )
                      ] )
                ] )
          ; "required", `List [ `String "query"; `String "grain" ]
          ; "additionalProperties", `Bool false
          ] )
    ]
;;

(* The answer to one message.
   [signature] and [interpretation] are those of the server, and [message]
   the message, parsed. Returns [Some] of the answer, a JSON-RPC result or
   error under the [id] of the request, or [None] for a notification, which
   has no [id] and gets no answer. *)
let answer signature interpretation message =
  let open Yojson.Safe.Util in
  let params = path [ "params" ] message |> Stdlib.Option.value ~default:`Null in
  let requested = path [ "_meta"; "io.modelcontextprotocol/protocolVersion" ] params in
  let capabilities =
    path [ "_meta"; "io.modelcontextprotocol/clientCapabilities" ] params
  in
  let outcome =
    match path [ "method" ] message with
    (* The earlier revisions give this error the code -32602; this one,
       -32022. *)
    | Some (`String "initialize") ->
      Error
        ( -32602
        , "Unsupported protocol version"
        , [ ( "data"
            , `Assoc
                [ "supported", `List [ `String protocol_version ]
                ; ( "requested"
                  , Stdlib.Option.value ~default:`Null (path [ "protocolVersion" ] params)
                  )
                ] )
          ] )
    | Some (`String _) when requested = None || capabilities = None ->
      Error
        ( -32602
        , "a request must carry io.modelcontextprotocol/protocolVersion and \
           io.modelcontextprotocol/clientCapabilities in its _meta"
        , [] )
    | Some (`String _) when requested <> Some (`String protocol_version) ->
      Error
        ( -32022
        , "Unsupported protocol version"
        , [ ( "data"
            , `Assoc
                [ "supported", `List [ `String protocol_version ]
                ; "requested", Stdlib.Option.value ~default:`Null requested
                ] )
          ] )
    | Some (`String "server/discover") ->
      Ok
        (`Assoc
            [ "resultType", `String "complete"
            ; "supportedVersions", `List [ `String protocol_version ]
            ; "capabilities", `Assoc [ "tools", `Assoc [] ]
            ; "ttlMs", `Int 0
            ; "cacheScope", `String "private"
            ; ( "_meta"
              , `Assoc
                  [ ( "io.modelcontextprotocol/serverInfo"
                    , `Assoc [ "name", `String "clearwater"; "version", `String "0.1.0" ]
                    )
                  ] )
            ])
    | Some (`String "tools/list") ->
      Ok
        (`Assoc
            [ "resultType", `String "complete"
            ; "tools", `List [ run_tool ]
            ; "ttlMs", `Int 0
            ; "cacheScope", `String "private"
            ])
    | Some (`String "tools/call") ->
      (match
         ( path [ "name" ] params
         , path [ "arguments"; "query" ] params
         , path [ "arguments"; "grain" ] params )
       with
       | Some (`String "run"), Some (`String query), Some (`String text) ->
         (match Command.read_grain text with
          | None ->
            Ok
              (`Assoc
                  [ "resultType", `String "complete"
                  ; ( "content"
                    , `List
                        [ `Assoc
                            [ "type", `String "text"
                            ; ( "text"
                              , `String
                                  ("the grain "
                                   ^ text
                                   ^ " is not of the form ALIAS.COLUMN") )
                            ]
                        ] )
                  ; "isError", `Bool true
                  ])
          | Some grain ->
            let asked =
              path [ "arguments"; "ask_for_exemption" ] params = Some (`Bool true)
            in
            (* A client that declares elicitation with no mode, or with the
               form mode, can ask in a form. *)
            let can_ask =
              match path [ "elicitation" ] (Stdlib.Option.get capabilities) with
              | Some (`Assoc []) -> true
              | Some (`Assoc modes) -> Stdlib.List.mem_assoc "form" modes
              | _ -> false
            in
            let response = path [ "inputResponses"; "exemption" ] params in
            let exemption = Stdlib.Option.map Exemption.from_elicitation response in
            let verdict, outcome =
              Command.run
                ?exemption:(Stdlib.Option.bind exemption Stdlib.Result.to_option)
                signature
                interpretation
                grain
                query
            in
            (match verdict, outcome with
             | Command.Rejected reasons, None when asked && can_ask && response = None ->
               Ok
                 (`Assoc
                     [ "resultType", `String "input_required"
                     ; ( "inputRequests"
                       , `Assoc
                           [ ( "exemption"
                             , `Assoc
                                 [ "method", `String "elicitation/create"
                                 ; ( "params"
                                   , `Assoc
                                       [ "mode", `String "form"
                                       ; ( "message"
                                         , `String
                                             ("Clearwater rejected a query that the \
                                               model wants to run: "
                                              ^ query
                                              ^ ". Why: "
                                              ^ Stdlib.String.concat "; " reasons
                                              ^ ". To let it run once, give your reason; \
                                                 nothing is stored.") )
                                       ; ( "requestedSchema"
                                         , `Assoc
                                             [ "type", `String "object"
                                             ; ( "properties"
                                               , `Assoc
                                                   [ ( "reason"
                                                     , `Assoc
                                                         [ "type", `String "string"
                                                         ; "title", `String "Reason"
                                                         ; ( "description"
                                                           , `String
                                                               "Why this query may run \
                                                                once although the check \
                                                                rejected it" )
                                                         ] )
                                                   ] )
                                             ; "required", `List [ `String "reason" ]
                                             ] )
                                       ] )
                                 ] )
                           ] )
                     ])
             | _ ->
               (* Why no exemption was given, when one was asked for and
                  none came: the model reads it with the reasons. *)
               let refusal =
                 match verdict, exemption with
                 | Command.Rejected _, Some (Error why) -> [ "not exempted: " ^ why ]
                 | Command.Rejected _, None when asked && not can_ask ->
                   [ "not exempted: the client cannot ask a person" ]
                 | _ -> []
               in
               let failure =
                 match outcome with
                 | Some (Error message) ->
                   [ "PostgreSQL did not run the query: " ^ message ]
                 | _ -> []
               in
               let ran =
                 match outcome with
                 | Some (Ok _) -> true
                 | _ -> false
               in
               Ok
                 (`Assoc
                     [ "resultType", `String "complete"
                     ; ( "content"
                       , `List
                           [ `Assoc
                               [ "type", `String "text"
                               ; ( "text"
                                 , `String
                                     (Stdlib.String.concat
                                        "\n"
                                        (Command.report
                                           ?exemption:
                                             (Stdlib.Option.bind
                                                exemption
                                                Stdlib.Result.to_option)
                                           verdict
                                           outcome
                                         @ refusal
                                         @ failure)) )
                               ]
                           ] )
                     ; "isError", `Bool (not ran)
                     ])))
       | Some (`String "run"), _, _ ->
         Error (-32602, "the tool run takes a query and a grain, both strings", [])
       | Some (`String name), _, _ -> Error (-32602, "Unknown tool: " ^ name, [])
       | _ -> Error (-32602, "tools/call names no tool", []))
    | Some (`String name) -> Error (-32601, "Method not found: " ^ name, [])
    | _ -> Error (-32600, "Invalid Request", [])
  in
  match path [ "id" ] message with
  | None | Some `Null -> None
  | Some id ->
    Some
      (`Assoc
          [ "jsonrpc", `String "2.0"
          ; "id", id
          ; (match outcome with
             | Ok result -> "result", result
             | Error (code, text, data) ->
               "error", `Assoc ([ "code", `Int code; "message", `String text ] @ data))
          ])
;;

(* Serves the tool until the standard input closes. A line that is no JSON
   gets the error of the protocol for it, under no [id]; any other failure
   while answering is an internal error, so that one bad request does not
   end the server.
   [signature] and [interpretation] are those of the server. Returns when
   the standard input closes. *)
let serve signature interpretation =
  try
    while true do
      let line = Stdlib.String.trim (input_line stdin) in
      if line <> ""
      then (
        let reply =
          match Yojson.Safe.from_string line with
          | exception Yojson.Json_error _ ->
            Some
              (`Assoc
                  [ "jsonrpc", `String "2.0"
                  ; "id", `Null
                  ; ( "error"
                    , `Assoc [ "code", `Int (-32700); "message", `String "Parse error" ] )
                  ])
          | message ->
            (try answer signature interpretation message with
             | e ->
               Some
                 (`Assoc
                     [ "jsonrpc", `String "2.0"
                     ; ( "id"
                       , Stdlib.Option.value
                           ~default:`Null
                           (Yojson.Safe.Util.path [ "id" ] message) )
                     ; ( "error"
                       , `Assoc
                           [ "code", `Int (-32603)
                           ; "message", `String ("Internal error: " ^ Printexc.to_string e)
                           ] )
                     ]))
        in
        match reply with
        | Some r ->
          print_string (Yojson.Safe.to_string r);
          print_newline ()
        | None -> ())
    done
  with
  | End_of_file -> ()
;;

(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The ways in which a person lets a rejected query run once. On the command
   line it is the flag [--exempt REASON]; through the MCP server it is the
   answer of the person behind the client to the question that the server
   puts after a rejection. Only a person gives an exemption:
   no mark inside the text of a query exempts it, since whoever writes the
   query would write the mark too. Every exemption carries the reason that
   the person gave, and nothing is kept: it holds for one run of one query.
   An exempt query is not covered by what the check guarantees, and what the
   program prints says that the query was rejected, why, and that a person
   exempted it with this reason. This file is the one place where a
   rejection can be set aside. *)

(* An exemption: the reason that a person gave for it. Only the functions of
   this file make one. *)
type t = { reason : string }

(* The exemption that the flag [--exempt] gives.
   [text] is the value of the flag. Returns [Ok] of the exemption, whose
   reason is [text] without the blanks around it, or [Error] when no reason
   is left: no reason, no exemption. *)
let from_flag text =
  let reason = String.trim text in
  if reason = "" then Error "an exemption needs a reason" else Ok { reason }
;;

(* The exemption that a person gave through the client of the MCP server:
   the answer to the question, as the client sends it back,
   [{"action": "accept", "content": {"reason": ...}}]. The client shows the
   question to the person and sends what the person wrote; that a person,
   and not the model, answered is what the client vouches for.
   [answer] is the answer. Returns [Ok] of the exemption, whose reason is
   the one written without the blanks around it, or [Error] of why there is
   none: the person declined, dismissed the question, or wrote no reason. *)
let from_elicitation answer =
  match Yojson.Safe.Util.path [ "action" ] answer with
  | Some (`String "accept") ->
    (match Yojson.Safe.Util.path [ "content"; "reason" ] answer with
     | Some (`String text) ->
       let reason = String.trim text in
       if reason = "" then Error "the person gave no reason" else Ok { reason }
     | _ -> Error "the person gave no reason")
  | Some (`String "decline") -> Error "the person declined"
  | Some (`String "cancel") -> Error "the person dismissed the question"
  | _ -> Error "the answer of the client is of an unknown form"
;;

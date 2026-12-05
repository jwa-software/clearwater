(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The ways in which a person lets a rejected query run once. On the command
   line it is the flag [--exempt REASON]. Only a person gives an exemption:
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

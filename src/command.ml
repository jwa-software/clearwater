(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The check of one query against a signature, from the text of the query
   to a verdict. A query is accepted only when it is elaborated and the
   extracted check finds no obstruction in it; whatever is not shown to be
   safe is rejected, a query outside the fragment included. The query is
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

(* What an obstruction means, in the words of SQL. A filter directly above a
   scan is where elaboration puts the conditions of [WHERE] and [ON] that
   speak of that scan's alias alone, so a missing guard is said of [WHERE].
   [obstruction] is the obstruction. Returns one sentence, which names the
   relation and its alias as the query writes them. *)
let describe obstruction =
  match obstruction with
  | Noninterference.Obstruction.UnguardedScan (r, a) ->
    Printf.sprintf
      "%s as %s: WHERE does not include its validity, written on %s"
      (ocaml_string r)
      (ocaml_string a)
      (ocaml_string a)
  | Noninterference.Obstruction.UndeclaredRelation r ->
    Printf.sprintf "%s: the signature declares no such relation" (ocaml_string r)
;;

(* The verdict on a query.
   [signature] is the signature that the query is checked against, and
   [text] the query in SQL. Returns [Accepted], or [Rejected] of why the
   query was not elaborated, with the byte offset of the part at fault where
   it is known, or of every obstruction that the check found. *)
let check signature text =
  match Elaboration.elaborate text with
  | Error { Elaboration.message; location = None } -> Rejected [ message ]
  | Error { Elaboration.message; location = Some n } ->
    Rejected [ Printf.sprintf "%s (at byte %d)" message n ]
  | Ok expression ->
    (match Noninterference.obstructions signature expression with
     | [] -> Accepted
     | obstructions -> Rejected (Stdlib.List.map describe obstructions))
;;

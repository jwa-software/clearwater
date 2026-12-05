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
   scan is where elaboration puts the conditions of [WHERE] and [ON] that
   speak of that scan's alias alone, so a missing guard is said of [WHERE].
   [obstruction] is the obstruction. Returns one sentence, which names the
   relation, its alias and its columns as the query writes them. *)
let describe obstruction =
  match obstruction with
  | Admissibility.Obstruction.Guard (Noninterference.Obstruction.UnguardedScan (r, a)) ->
    Printf.sprintf
      "%s as %s: WHERE does not include its validity, written on %s"
      (ocaml_string r)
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
   [signature] is the signature that the query is checked against, [grain]
   the attribute that one counted row stands for, and [text] the query in
   SQL. Returns [Accepted], or [Rejected] of why the query was not
   elaborated, with the byte offset of the part at fault where it is known,
   or of every obstruction that the check found. *)
let check signature grain text =
  match Elaboration.elaborate text with
  | Error { Elaboration.message; location = None } -> Rejected [ message ]
  | Error { Elaboration.message; location = Some n } ->
    Rejected [ Printf.sprintf "%s (at byte %d)" message n ]
  | Ok expression ->
    (match Admissibility.check signature grain expression with
     | [] -> Accepted
     | obstructions -> Rejected (Stdlib.List.map describe obstructions))
;;

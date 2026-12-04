(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* A signature read from a file of JSON, the form in which a person writes it
   once for a data model:

   { "relations": [
       { "name": "condition",
         "columns": ["id", "patient_id", "verification_status"],
         "key": "id",
         "validity": "condition.verification_status IS DISTINCT FROM 'refuted'" },
       ... ] }

   [key] and [validity] may be left out. A validity is written in SQL, over
   the name of its relation as the alias of every column, and is read by
   elaboration, so that it takes exactly the conditions that a query takes.
   Trusted code: a signature is what the theorems assume, and this file is
   where it comes from. *)

(* [Clearwater] has a [List] and a [String] of its own, which [open
   Clearwater] puts in front of OCaml's, so OCaml's are written [Stdlib.List]
   and [Stdlib.String]. *)
open Clearwater
open Yojson.Safe.Util

(* The signature that a file declares. Each relation is declared once, its
   key is one of its columns, and its validity is a condition that speaks of
   it alone.
   [path] is the file. Returns [Ok] of the signature, or [Error] of a message
   that names the relation at fault, or says why the file was not read. *)
let read path =
  try
    let relations = Yojson.Safe.from_file path |> member "relations" |> to_list in
    let declared =
      Stdlib.List.map
        (fun r ->
           let name = member "name" r |> to_string in
           try
             let columns = member "columns" r |> to_list |> Stdlib.List.map to_string in
             let key = member "key" r |> to_string_option in
             (match key with
              | Some k when not (Stdlib.List.mem k columns) ->
                failwith ("its key " ^ k ^ " is not among its columns")
              | _ -> ());
             let validity =
               match member "validity" r |> to_string_option with
               | None -> None
               | Some condition ->
                 (match
                    Elaboration.elaborate
                      ("SELECT COUNT(*) FROM " ^ name ^ " WHERE " ^ condition)
                  with
                  | Ok
                      (Expression.Aggregate
                         (_, _, Expression.Filter (p, Expression.Scan _))) -> Some p
                  | Ok _ -> failwith "its validity is not a condition on it"
                  | Error f -> failwith ("its validity: " ^ f.Elaboration.message))
             in
             ( name
             , Signature.Relation.Coq_introduction
                 ( Stdlib.List.map Elaboration.ascii_string columns
                 , Option.map Elaboration.ascii_string key
                 , validity ) )
           with
           | Failure message -> failwith ("relation " ^ name ^ ": " ^ message)
           | Type_error (message, _) ->
             failwith ("relation " ^ name ^ ": a field of the wrong form, " ^ message))
        relations
    in
    let names = Stdlib.List.map fst declared in
    Stdlib.List.iteri
      (fun i n ->
         if Stdlib.List.mem n (Stdlib.List.filteri (fun j _ -> j < i) names)
         then failwith ("relation " ^ n ^ ": declared twice"))
      names;
    Ok
      (Map.Sorted.Coq_convert.Coq_from.list
         Ascii.String.compare
         (Stdlib.List.map (fun (n, r) -> Elaboration.ascii_string n, r) declared))
  with
  | Failure message -> Error message
  | Sys_error message -> Error message
  | Yojson.Json_error message -> Error ("not JSON: " ^ message)
  | Type_error (message, _) -> Error ("a field of the wrong form: " ^ message)
;;

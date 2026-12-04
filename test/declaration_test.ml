(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Reading a signature from a file. A file that declares the relations of a
   count of conditions coded as type 2 diabetes, and an observation whose
   validity is a conjunction, must give exactly the relations written here;
   files at fault must be refused with a message that says why. The files
   are written by the test into the directory of temporary files, so that no
   file of the repository has to hold JSON. *)

open Clearwater
open Clearwater_trusted

(* An attribute of a query. [alias] is the alias of its relation and
   [column] its column. Returns the attribute, a pair of the two. *)
let attribute alias column =
  Elaboration.ascii_string alias, Elaboration.ascii_string column
;;

let () =
  let name = Elaboration.ascii_string in
  let file contents =
    let path = Filename.temp_file "signature" ".json" in
    Out_channel.with_open_text path (fun c -> Out_channel.output_string c contents);
    path
  in
  let distinct relation s =
    Predicate.IsDistinctFrom
      ( Operand.Attribute (attribute relation "status")
      , Operand.Constant (Value.Text (name s)) )
  in
  let good =
    file
      {|{ "relations": [
          { "name": "patient", "columns": ["id"], "key": "id" },
          { "name": "condition",
            "columns": ["id", "patient_id", "verification_status"],
            "key": "id",
            "validity": "condition.verification_status IS DISTINCT FROM 'refuted'" },
          { "name": "condition_coding", "columns": ["condition_id", "system", "code"] },
          { "name": "observation",
            "columns": ["id", "patient_id", "status"],
            "key": "id",
            "validity": "observation.status IS DISTINCT FROM 'entered-in-error' AND observation.status IS DISTINCT FROM 'cancelled'" } ] }|}
  in
  let expected =
    [ ( "patient"
      , Signature.Relation.Coq_introduction ([ name "id" ], Some (name "id"), None) )
    ; ( "condition"
      , Signature.Relation.Coq_introduction
          ( [ name "id"; name "patient_id"; name "verification_status" ]
          , Some (name "id")
          , Some
              (Predicate.IsDistinctFrom
                 ( Operand.Attribute (attribute "condition" "verification_status")
                 , Operand.Constant (Value.Text (name "refuted")) )) ) )
    ; ( "condition_coding"
      , Signature.Relation.Coq_introduction
          ([ name "condition_id"; name "system"; name "code" ], None, None) )
    ; ( "observation"
      , Signature.Relation.Coq_introduction
          ( [ name "id"; name "patient_id"; name "status" ]
          , Some (name "id")
          , Some
              (Predicate.And
                 ( distinct "observation" "entered-in-error"
                 , distinct "observation" "cancelled" )) ) )
    ]
  in
  let refused =
    [ ( "a validity over another alias"
      , {|{ "relations": [ { "name": "condition", "columns": ["status"],
            "validity": "c.status IS DISTINCT FROM 'refuted'" } ] }|}
      , "relation condition" )
    ; ( "a relation declared twice"
      , {|{ "relations": [ { "name": "patient", "columns": ["id"] },
                           { "name": "patient", "columns": ["id"] } ] }|}
      , "declared twice" )
    ; ( "a key that is not a column"
      , {|{ "relations": [ { "name": "patient", "columns": ["id"], "key": "pid" } ] }|}
      , "is not among its columns" )
    ; "a file that is not JSON", {|{ "relations": [ |}, "not JSON"
    ]
  in
  (* Whether [part] occurs in [whole]. *)
  let contains whole part =
    let n = Stdlib.String.length part in
    let rec at i =
      i + n <= Stdlib.String.length whole
      && (Stdlib.String.sub whole i n = part || at (i + 1))
    in
    at 0
  in
  let failures =
    (match Declaration.read good with
     | Error message -> [ "the signature of the counts was refused: " ^ message ]
     | Ok s ->
       Stdlib.List.filter_map
         (fun (n, r) ->
            if Signature.find (name n) s = Some r
            then None
            else Some ("the relation " ^ n ^ " was not read as written"))
         expected)
    @ Stdlib.List.filter_map
        (fun (label, contents, part) ->
           match Declaration.read (file contents) with
           | Ok _ -> Some (label ^ ": read, and must be refused")
           | Error message when contains message part -> None
           | Error message ->
             Some
               (label
                ^ ": refused with \""
                ^ message
                ^ "\", which does not say \""
                ^ part
                ^ "\""))
        refused
  in
  Stdlib.List.iter (fun f -> prerr_endline ("failed: " ^ f)) failures;
  if failures <> []
  then exit 1
  else
    print_endline
      (Printf.sprintf
         "declaration_test: %d cases passed"
         (Stdlib.List.length expected + Stdlib.List.length refused))
;;

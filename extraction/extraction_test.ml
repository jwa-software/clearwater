(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The check of the first property, as extracted, on a query that counts the
   conditions coded as type 2 diabetes, on the same query with its scan of
   [condition] guarded, and on three small counts: of a relation that is not
   declared, and of observations under a validity of two conjuncts. Each
   case gives the obstructions that the check must report, exactly; the
   test names every case that fails. *)

(* [Clearwater] has a [List] module of its own, which [open Clearwater] puts
   in front of OCaml's, so OCaml's is written [Stdlib.List]. *)
open Clearwater

(* An OCaml character as the byte of its code, the highest bit first.
   [c] is the character. Returns the byte, as Principia's extraction test builds
   it. *)
let byte_of_char c =
  let bit i = if (Char.code c lsr i) land 1 = 1 then Bit.One else Bit.Zero in
  Byte.Coq_introduction (bit 7, bit 6, bit 5, bit 4, bit 3, bit 2, bit 1, bit 0)
;;

(* An OCaml string of ASCII characters as the extracted string it spells.
   [s] is the string. Returns the [Ascii.String], which the extraction keeps
   as the list of its characters. *)
let ascii_string s =
  Ascii.String.Coq_convert.Coq_from.list
    (Stdlib.List.map
       (fun c -> Ascii.Coq_convert.Coq_from.byte (byte_of_char c))
       (Stdlib.List.of_seq (Stdlib.String.to_seq s)))
;;

(* An attribute of a query. [alias] is the alias of its relation and
   [column] its column. Returns the attribute, a pair of the two. *)
let attribute alias column = ascii_string alias, ascii_string column

let () =
  (* The signature of the relations of the queries: a condition whose
     verification status is [refuted] does not count; [condition_coding]
     has no key, since a condition may have several codings; an observation
     counts unless its status is [entered-in-error] or [cancelled]. *)
  let signature =
    Map.Sorted.Coq_convert.Coq_from.list
      Ascii.String.compare
      [ ( ascii_string "patient"
        , Signature.Relation.Coq_introduction
            ([ ascii_string "id" ], Some (ascii_string "id"), None) )
      ; ( ascii_string "condition"
        , Signature.Relation.Coq_introduction
            ( [ ascii_string "id"
              ; ascii_string "patient_id"
              ; ascii_string "verification_status"
              ]
            , Some (ascii_string "id")
            , Some
                (Predicate.IsDistinctFrom
                   ( Operand.Attribute (attribute "condition" "verification_status")
                   , Operand.Constant (Value.Text (ascii_string "refuted")) )) ) )
      ; ( ascii_string "condition_coding"
        , Signature.Relation.Coq_introduction
            ( [ ascii_string "condition_id"; ascii_string "system"; ascii_string "code" ]
            , None
            , None ) )
      ; ( ascii_string "observation"
        , Signature.Relation.Coq_introduction
            ( [ ascii_string "id"; ascii_string "patient_id"; ascii_string "status" ]
            , Some (ascii_string "id")
            , Some
                (Predicate.And
                   ( Predicate.IsDistinctFrom
                       ( Operand.Attribute (attribute "observation" "status")
                       , Operand.Constant (Value.Text (ascii_string "entered-in-error"))
                       )
                   , Predicate.IsDistinctFrom
                       ( Operand.Attribute (attribute "observation" "status")
                       , Operand.Constant (Value.Text (ascii_string "cancelled")) ) )) ) )
      ]
  in
  (* A count over the observations under the conditions [ps], each on the
     status of [o], with the [ps] joined by [AND] in one filter. *)
  let observations ps =
    let excluded s =
      Predicate.IsDistinctFrom
        ( Operand.Attribute (attribute "o" "status")
        , Operand.Constant (Value.Text (ascii_string s)) )
    in
    let filter =
      match Stdlib.List.rev_map excluded ps with
      | last :: before ->
        Stdlib.List.fold_left (fun q p -> Predicate.And (p, q)) last before
      | [] -> invalid_arg "observations: no condition"
    in
    Expression.Aggregate
      ( []
      , [ Aggregator.Count ]
      , Expression.Filter
          (filter, Expression.Scan (ascii_string "observation", ascii_string "o")) )
  in
  (* The count of type 2 diabetes around a given scan of [condition]: the
     condition on the codes is on the scan of [condition_coding], where
     elaboration puts it, since it speaks of that relation only. *)
  let query condition =
    Expression.Aggregate
      ( []
      , [ Aggregator.Count ]
      , Expression.Join
          ( attribute "c" "id"
          , attribute "cc" "condition_id"
          , Expression.Join
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , Expression.Scan (ascii_string "patient", ascii_string "p")
              , condition )
          , Expression.Filter
              ( Predicate.Or
                  ( Predicate.Comparison
                      ( Comparator.EqualTo
                      , Operand.Attribute (attribute "cc" "code")
                      , Operand.Constant (Value.Text (ascii_string "E11")) )
                  , Predicate.Comparison
                      ( Comparator.EqualTo
                      , Operand.Attribute (attribute "cc" "code")
                      , Operand.Constant (Value.Text (ascii_string "44054006")) ) )
              , Expression.Scan (ascii_string "condition_coding", ascii_string "cc") ) )
      )
  in
  let cases =
    [ ( "the count of type 2 diabetes, whose scan of condition no filter guards"
      , query (Expression.Scan (ascii_string "condition", ascii_string "c"))
      , [ Noninterference.Obstruction.UnguardedScan
            (ascii_string "condition", ascii_string "c")
        ] )
    ; ( "the same query with the validity of condition, read at c, on its scan"
      , query
          (Expression.Filter
             ( Predicate.IsDistinctFrom
                 ( Operand.Attribute (attribute "c" "verification_status")
                 , Operand.Constant (Value.Text (ascii_string "refuted")) )
             , Expression.Scan (ascii_string "condition", ascii_string "c") ))
      , [] )
    ; ( "a scan of a relation that the signature does not declare"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.Scan (ascii_string "encounter", ascii_string "e") )
      , [ Noninterference.Obstruction.UndeclaredRelation (ascii_string "encounter") ] )
    ; ( "a validity of two conjuncts, both on the scan in the other order"
      , observations [ "cancelled"; "entered-in-error" ]
      , [] )
    ; ( "a validity of two conjuncts, one of them missing from the scan"
      , observations [ "entered-in-error" ]
      , [ Noninterference.Obstruction.UnguardedScan
            (ascii_string "observation", ascii_string "o")
        ] )
    ]
  in
  let failed =
    Stdlib.List.filter
      (fun (_, expression, expected) ->
         Noninterference.obstructions signature expression <> expected)
      cases
  in
  Stdlib.List.iter (fun (label, _, _) -> prerr_endline ("failed: " ^ label)) failed;
  if failed <> []
  then exit 1
  else
    print_endline
      (Printf.sprintf "extraction_test: %d cases passed" (Stdlib.List.length cases))
;;

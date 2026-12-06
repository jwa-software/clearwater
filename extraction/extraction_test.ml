(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The check of the first property, as extracted, on a query that counts the
   conditions coded as type 2 diabetes, on the same query with its scan of
   [condition] guarded, and on three small counts: of a relation that is not
   declared, and of observations under a validity of two conjuncts. Each
   case gives the obstructions that the check must report, exactly. Then the
   semantics, as extracted, on five queries over a small database whose
   results are worked out by hand: a guarded count, a join that a coding
   given twice doubles, a semijoin that does not, [COUNT] of a column over a
   left join, and [COUNT(DISTINCT ...)]. The test names every case that
   fails. *)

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
  (* The database of the evaluations. Patient 1 has a confirmed condition
     coded E11, with the coding given twice, and a refuted one; patient 2
     has a condition with no status, coded I10; patient 3 has none. The
     values of the keys are texts, which the semantics compares as it
     compares numbers. *)
  let text s = Value.Text (ascii_string s) in
  let patients =
    [ [ attribute "patient" "id", text "1" ]
    ; [ attribute "patient" "id", text "2" ]
    ; [ attribute "patient" "id", text "3" ]
    ]
  in
  let conditions =
    [ [ attribute "condition" "id", text "10"
      ; attribute "condition" "patient_id", text "1"
      ; attribute "condition" "verification_status", text "confirmed"
      ]
    ; [ attribute "condition" "id", text "11"
      ; attribute "condition" "patient_id", text "1"
      ; attribute "condition" "verification_status", text "refuted"
      ]
    ; [ attribute "condition" "id", text "12"
      ; attribute "condition" "patient_id", text "2"
      ; attribute "condition" "verification_status", Value.Null
      ]
    ]
  in
  let codings =
    [ [ attribute "condition_coding" "condition_id", text "10"
      ; attribute "condition_coding" "system", text "icd10"
      ; attribute "condition_coding" "code", text "E11"
      ]
    ; [ attribute "condition_coding" "condition_id", text "10"
      ; attribute "condition_coding" "system", text "icd10"
      ; attribute "condition_coding" "code", text "E11"
      ]
    ; [ attribute "condition_coding" "condition_id", text "12"
      ; attribute "condition_coding" "system", text "icd10"
      ; attribute "condition_coding" "code", text "I10"
      ]
    ]
  in
  let database r =
    if r = ascii_string "patient"
    then Oracle.relation patients
    else if r = ascii_string "condition"
    then Oracle.relation conditions
    else if r = ascii_string "condition_coding"
    then Oracle.relation codings
    else Oracle.relation []
  in
  (* The numbers 0, 1 and 2 as values, and the count of a tuple that is
     there once. *)
  let zero =
    Value.Number (Rational.Fast.Coq_convert.Coq_from.Coq_bin.signed Bin.Signed.Zero)
  in
  let one =
    Value.Number
      (Rational.Fast.Coq_convert.Coq_from.Coq_bin.signed
         (Bin.Signed.Positive Nat.Fast.Unity))
  in
  let two =
    Value.Number
      (Rational.Fast.Coq_convert.Coq_from.Coq_bin.signed
         (Bin.Signed.Positive (Nat.Fast.AppendZero Nat.Fast.Unity)))
  in
  let once = Nat0.Fast.Positive Nat.Fast.Unity in
  (* The attribute under which an aggregate gives its first value. *)
  let first = attribute "" "1" in
  let guarded =
    Expression.Filter
      ( Predicate.IsDistinctFrom
          ( Operand.Attribute (attribute "c" "verification_status")
          , Operand.Constant (Value.Text (ascii_string "refuted")) )
      , Expression.Scan (ascii_string "condition", ascii_string "c") )
  in
  let coded =
    Expression.Join
      ( attribute "c" "id"
      , attribute "cc" "condition_id"
      , Expression.Scan (ascii_string "condition", ascii_string "c")
      , Expression.Filter
          ( Predicate.Comparison
              ( Comparator.EqualTo
              , Operand.Attribute (attribute "cc" "code")
              , Operand.Constant (Value.Text (ascii_string "E11")) )
          , Expression.Scan (ascii_string "condition_coding", ascii_string "cc") ) )
  in
  let evaluations =
    [ ( "a guarded count of the conditions passes over the refuted one"
      , Expression.Aggregate ([], [ Aggregator.Count ], guarded)
      , [ [ first, two ], once ] )
    ; ( "a join counts a condition twice when its coding is given twice"
      , Expression.Aggregate ([], [ Aggregator.Count ], coded)
      , [ [ first, two ], once ] )
    ; ( "a semijoin counts the patient once however many codings match"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.SemiJoin
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , Expression.Scan (ascii_string "patient", ascii_string "p")
              , coded ) )
      , [ [ first, one ], once ] )
    ; ( "COUNT of a column over a left join gives 0 to a patient with no partner"
      , Expression.Aggregate
          ( [ attribute "p" "id" ]
          , [ Aggregator.CountOf (attribute "c" "id") ]
          , Expression.LeftJoin
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , Expression.Scan (ascii_string "patient", ascii_string "p")
              , guarded ) )
      , [ [ attribute "p" "id", text "1"; first, one ], once
        ; [ attribute "p" "id", text "2"; first, one ], once
        ; [ attribute "p" "id", text "3"; first, zero ], once
        ] )
    ; ( "COUNT(DISTINCT ...) counts each patient of a condition once"
      , Expression.Aggregate
          ( []
          , [ Aggregator.CountOf (attribute "c" "patient_id") ]
          , Expression.Distinct
              (Expression.Project
                 ( [ attribute "c" "patient_id" ]
                 , Expression.Scan (ascii_string "condition", ascii_string "c") )) )
      , [ [ first, two ], once ] )
    ]
  in
  let failed =
    Stdlib.List.filter_map
      (fun (label, expression, expected) ->
         if Noninterference.obstructions signature expression <> expected
         then Some label
         else None)
      cases
    @ Stdlib.List.filter_map
        (fun (label, expression, expected) ->
           if
             Stdlib.List.sort compare (Oracle.run database expression)
             <> Stdlib.List.sort compare expected
           then Some label
           else None)
        evaluations
  in
  Stdlib.List.iter (fun label -> prerr_endline ("failed: " ^ label)) failed;
  if failed <> []
  then exit 1
  else
    print_endline
      (Printf.sprintf
         "extraction_test: %d cases passed"
         (Stdlib.List.length cases + Stdlib.List.length evaluations))
;;

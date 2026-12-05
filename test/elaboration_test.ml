(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Elaboration on queries inside the fragment, each of which must give
   exactly the expression written here, and on forms outside it, each of
   which must be rejected with a message that says why. The first accepted
   query counts the conditions coded as type 2 diabetes; the test of the
   extraction builds its expression by hand too. Some cases go through an
   interpretation whose tables are named apart from the relations. The test
   reports every case that fails and names it. *)

open Clearwater
open Clearwater_trusted

(* An attribute of a query. [alias] is the alias of its relation and
   [column] its column. Returns the attribute, a pair of the two. *)
let attribute alias column =
  Elaboration.ascii_string alias, Elaboration.ascii_string column
;;

let () =
  let name = Elaboration.ascii_string in
  let column a c = Operand.Attribute (attribute a c) in
  let text s = Operand.Constant (Value.Text (Elaboration.ascii_string s)) in
  let number n =
    Operand.Constant
      (Value.Number
         (Rational.Fast.Coq_convert.Coq_from.Coq_bin.signed (Elaboration.integer n)))
  in
  let compare c a b = Predicate.Comparison (c, a, b) in
  let scan r a = Expression.Scan (name r, name a) in
  let accepted =
    [ ( "the count of type 2 diabetes"
      , "SELECT COUNT(*) FROM patient p JOIN condition c ON c.patient_id = p.id JOIN \
         condition_coding cc ON cc.condition_id = c.id WHERE cc.code IN ('E11', \
         '44054006')"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.Join
              ( attribute "c" "id"
              , attribute "cc" "condition_id"
              , Expression.Join
                  ( attribute "p" "id"
                  , attribute "c" "patient_id"
                  , scan "patient" "p"
                  , scan "condition" "c" )
              , Expression.Filter
                  ( Predicate.Or
                      ( compare Comparator.EqualTo (column "cc" "code") (text "E11")
                      , compare Comparator.EqualTo (column "cc" "code") (text "44054006")
                      )
                  , scan "condition_coding" "cc" ) ) ) )
    ; ( "a grouped sum and average, with conditions of ON and of WHERE on both sides"
      , "SELECT c.code, SUM(o.value), AVG(o.value) FROM condition c JOIN observation o \
         ON o.patient_id = c.patient_id AND o.status IS DISTINCT FROM 'entered-in-error' \
         AND c.code = 'E11' WHERE c.onset IS NULL AND NOT (c.severity = -3) GROUP BY \
         c.code"
      , Expression.Aggregate
          ( [ attribute "c" "code" ]
          , [ Aggregator.Sum (attribute "o" "value")
            ; Aggregator.Average (attribute "o" "value")
            ]
          , Expression.Join
              ( attribute "c" "patient_id"
              , attribute "o" "patient_id"
              , Expression.Filter
                  ( Predicate.And
                      ( compare Comparator.EqualTo (column "c" "code") (text "E11")
                      , Predicate.And
                          ( Predicate.IsNull (column "c" "onset")
                          , Predicate.Not
                              (compare
                                 Comparator.EqualTo
                                 (column "c" "severity")
                                 (number (-3))) ) )
                  , scan "condition" "c" )
              , Expression.Filter
                  ( Predicate.IsDistinctFrom (column "o" "status", text "entered-in-error")
                  , scan "observation" "o" ) ) ) )
    ; ( "a minimum and a maximum over a relation with no alias, under four conditions"
      , "SELECT MIN(patient.birth_year), MAX(patient.birth_year) FROM patient WHERE \
         patient.gender <> 'unknown' AND patient.birth_year >= 1950 AND patient.deceased \
         IS NOT NULL AND patient.status IS NOT DISTINCT FROM 'active'"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Minimum (attribute "patient" "birth_year")
            ; Aggregator.Maximum (attribute "patient" "birth_year")
            ]
          , Expression.Filter
              ( Predicate.And
                  ( compare
                      Comparator.NotEqualTo
                      (column "patient" "gender")
                      (text "unknown")
                  , Predicate.And
                      ( compare
                          Comparator.GreaterThanOrEqualTo
                          (column "patient" "birth_year")
                          (number 1950)
                      , Predicate.And
                          ( Predicate.Not (Predicate.IsNull (column "patient" "deceased"))
                          , Predicate.Not
                              (Predicate.IsDistinctFrom
                                 (column "patient" "status", text "active")) ) ) )
              , scan "patient" "patient" ) ) )
    ; ( "the count of type 2 diabetes with EXISTS, as Illustration.rewritten"
      , "SELECT COUNT(*) FROM patient p WHERE EXISTS (SELECT 1 FROM condition c JOIN \
         condition_coding cc ON cc.condition_id = c.id WHERE c.patient_id = p.id AND \
         c.verification_status IS DISTINCT FROM 'refuted' AND cc.code IN ('E11', \
         '44054006'))"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.SemiJoin
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , scan "patient" "p"
              , Expression.Join
                  ( attribute "c" "id"
                  , attribute "cc" "condition_id"
                  , Expression.Filter
                      ( Predicate.IsDistinctFrom
                          (column "c" "verification_status", text "refuted")
                      , scan "condition" "c" )
                  , Expression.Filter
                      ( Predicate.Or
                          ( compare Comparator.EqualTo (column "cc" "code") (text "E11")
                          , compare
                              Comparator.EqualTo
                              (column "cc" "code")
                              (text "44054006") )
                      , scan "condition_coding" "cc" ) ) ) ) )
    ; ( "an IN over a subquery"
      , "SELECT COUNT(*) FROM patient p WHERE p.id IN (SELECT c.patient_id FROM \
         condition c WHERE c.verification_status IS DISTINCT FROM 'refuted')"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.SemiJoin
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , scan "patient" "p"
              , Expression.Filter
                  ( Predicate.IsDistinctFrom
                      (column "c" "verification_status", text "refuted")
                  , scan "condition" "c" ) ) ) )
    ; ( "a LEFT JOIN, with conditions of ON and of WHERE on both sides"
      , "SELECT p.id, COUNT(*) FROM patient p LEFT JOIN condition c ON c.patient_id = \
         p.id AND c.verification_status IS DISTINCT FROM 'refuted' WHERE p.id > 3 AND \
         c.code = 'E11' GROUP BY p.id"
      , Expression.Aggregate
          ( [ attribute "p" "id" ]
          , [ Aggregator.Count ]
          , Expression.Filter
              ( compare Comparator.EqualTo (column "c" "code") (text "E11")
              , Expression.LeftJoin
                  ( attribute "p" "id"
                  , attribute "c" "patient_id"
                  , Expression.Filter
                      ( compare Comparator.GreaterThan (column "p" "id") (number 3)
                      , scan "patient" "p" )
                  , Expression.Filter
                      ( Predicate.IsDistinctFrom
                          (column "c" "verification_status", text "refuted")
                      , scan "condition" "c" ) ) ) ) )
    ; ( "an inner join after a LEFT JOIN, with a condition of WHERE on its right side"
      , "SELECT COUNT(*) FROM patient p LEFT JOIN condition c ON c.patient_id = p.id \
         JOIN condition_coding cc ON cc.condition_id = c.id WHERE c.code = 'E11'"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.Join
              ( attribute "c" "id"
              , attribute "cc" "condition_id"
              , Expression.Filter
                  ( compare Comparator.EqualTo (column "c" "code") (text "E11")
                  , Expression.LeftJoin
                      ( attribute "p" "id"
                      , attribute "c" "patient_id"
                      , scan "patient" "p"
                      , scan "condition" "c" ) )
              , scan "condition_coding" "cc" ) ) )
    ; ( "a COUNT with DISTINCT"
      , "SELECT COUNT(DISTINCT c.patient_id) FROM condition c WHERE \
         c.verification_status IS DISTINCT FROM 'refuted'"
      , Expression.Aggregate
          ( []
          , [ Aggregator.CountOf (attribute "c" "patient_id") ]
          , Expression.Distinct
              (Expression.Project
                 ( [ attribute "c" "patient_id" ]
                 , Expression.Filter
                     ( Predicate.IsDistinctFrom
                         (column "c" "verification_status", text "refuted")
                     , scan "condition" "c" ) )) ) )
    ; ( "a COUNT with DISTINCT and GROUP BY"
      , "SELECT c.code, COUNT(DISTINCT c.patient_id) FROM condition c GROUP BY c.code"
      , Expression.Aggregate
          ( [ attribute "c" "code" ]
          , [ Aggregator.CountOf (attribute "c" "patient_id") ]
          , Expression.Distinct
              (Expression.Project
                 ( [ attribute "c" "code"; attribute "c" "patient_id" ]
                 , scan "condition" "c" )) ) )
    ; ( "a COUNT of a column over a LEFT JOIN"
      , "SELECT p.id, COUNT(c.id) FROM patient p LEFT JOIN condition c ON c.patient_id = \
         p.id GROUP BY p.id"
      , Expression.Aggregate
          ( [ attribute "p" "id" ]
          , [ Aggregator.CountOf (attribute "c" "id") ]
          , Expression.LeftJoin
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , scan "patient" "p"
              , scan "condition" "c" ) ) )
    ]
  in
  let rejected =
    [ ( "a RIGHT JOIN"
      , "SELECT COUNT(*) FROM patient p RIGHT JOIN condition c ON c.patient_id = p.id"
      , "an inner JOIN and a LEFT JOIN" )
    ; ( "a condition of the ON of a LEFT JOIN on its left side"
      , "SELECT COUNT(*) FROM patient p LEFT JOIN condition c ON c.patient_id = p.id AND \
         p.id > 3"
      , "must speak of its right side" )
    ; ( "a NOT EXISTS"
      , "SELECT COUNT(*) FROM patient p WHERE NOT EXISTS (SELECT 1 FROM condition c \
         WHERE c.patient_id = p.id)"
      , "not under NOT or OR" )
    ; ( "a NOT IN over a subquery"
      , "SELECT COUNT(*) FROM patient p WHERE p.id NOT IN (SELECT c.patient_id FROM \
         condition c)"
      , "not under NOT or OR" )
    ; ( "an EXISTS under OR"
      , "SELECT COUNT(*) FROM patient p WHERE p.id = 1 OR EXISTS (SELECT 1 FROM \
         condition c WHERE c.patient_id = p.id)"
      , "not under NOT or OR" )
    ; ( "an EXISTS that does not speak of the query"
      , "SELECT COUNT(*) FROM patient p WHERE EXISTS (SELECT 1 FROM condition c)"
      , "needs one equality" )
    ; ( "an EXISTS on two equalities with the query"
      , "SELECT COUNT(*) FROM patient p WHERE EXISTS (SELECT 1 FROM condition c WHERE \
         c.patient_id = p.id AND c.id = p.id)"
      , "more than one equality" )
    ; ( "an aggregate in the SELECT of an EXISTS"
      , "SELECT COUNT(*) FROM patient p WHERE EXISTS (SELECT COUNT(*) FROM condition c \
         WHERE c.patient_id = p.id)"
      , "constants and columns only" )
    ; ( "an alias bound in the query and in a subquery"
      , "SELECT COUNT(*) FROM condition c WHERE EXISTS (SELECT 1 FROM condition c WHERE \
         c.id = c.patient_id)"
      , "bound both in the query and in a subquery" )
    ; ( "an IN whose subquery speaks of the query"
      , "SELECT COUNT(*) FROM patient p WHERE p.id IN (SELECT c.patient_id FROM \
         condition c WHERE c.id = p.id)"
      , "may not speak of the query" )
    ; ( "a subquery with GROUP BY"
      , "SELECT COUNT(*) FROM patient p WHERE p.id IN (SELECT c.patient_id FROM \
         condition c GROUP BY c.patient_id)"
      , "not taken in a subquery" )
    ; ( "a COUNT with DISTINCT beside another aggregate"
      , "SELECT COUNT(DISTINCT p.id), COUNT(*) FROM patient p"
      , "the one aggregate of a query" )
    ; ( "a SUM with DISTINCT"
      , "SELECT SUM(DISTINCT p.id) FROM patient p"
      , "with DISTINCT is not taken" )
    ; ( "a UNION"
      , "SELECT COUNT(*) FROM patient p UNION SELECT COUNT(*) FROM condition c"
      , "UNION" )
    ; ( "an ORDER BY with a LIMIT"
      , "SELECT COUNT(*) FROM patient p ORDER BY 1 LIMIT 3"
      , "is not taken" )
    ; ( "a column with no alias"
      , "SELECT COUNT(*) FROM patient p WHERE id = 1"
      , "alias of its relation" )
    ; ( "two relations in FROM"
      , "SELECT COUNT(*) FROM patient p, condition c WHERE c.patient_id = p.id"
      , "FROM must hold one item" )
    ; ( "a COUNT of two columns"
      , "SELECT COUNT(p.id, p.id) FROM patient p"
      , "count takes one column" )
    ; ( "a query with no aggregate"
      , "SELECT p.id FROM patient p GROUP BY p.id"
      , "must aggregate" )
    ; "a syntax error", "SELEC COUNT(*) FROM patient p", "syntax error"
    ; ( "an alias bound twice"
      , "SELECT COUNT(*) FROM patient p JOIN condition p ON p.id = p.patient_id"
      , "bound twice" )
    ; ( "a NOT IN"
      , "SELECT COUNT(*) FROM condition c WHERE c.code NOT IN ('E11')"
      , "AEXPR_IN" )
    ; ( "a condition of WHERE on two relations"
      , "SELECT COUNT(*) FROM patient p JOIN condition c ON c.patient_id = p.id WHERE \
         c.onset < p.birth"
      , "speak of one relation" )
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
  (* A layout of storage in which the tables are named apart from the
     relations, in a namespace of their own. *)
  let interpretation =
    { Interpretation.namespace = "fhir"
    ; tables = [ "patients", "patient"; "conditions", "condition" ]
    }
  in
  let interpreted =
    [ ( "a table with its namespace and one without, through an interpretation"
      , "SELECT COUNT(*) FROM fhir.patients p JOIN conditions c ON c.patient_id = p.id"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.Join
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , scan "patient" "p"
              , scan "condition" "c" ) ) )
    ; ( "a table with no alias, through an interpretation"
      , "SELECT COUNT(*) FROM conditions WHERE conditions.code = 'E11'"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.Filter
              ( compare Comparator.EqualTo (column "conditions" "code") (text "E11")
              , scan "condition" "conditions" ) ) )
    ; ( "a subquery, through an interpretation"
      , "SELECT COUNT(*) FROM patients p WHERE EXISTS (SELECT 1 FROM conditions c WHERE \
         c.patient_id = p.id)"
      , Expression.Aggregate
          ( []
          , [ Aggregator.Count ]
          , Expression.SemiJoin
              ( attribute "p" "id"
              , attribute "c" "patient_id"
              , scan "patient" "p"
              , scan "condition" "c" ) ) )
    ]
  in
  let interpreted_rejected =
    [ ( "a table that the interpretation does not name"
      , "SELECT COUNT(*) FROM observations o"
      , "is no relation of the interpretation" )
    ; ( "a table of another namespace"
      , "SELECT COUNT(*) FROM public.patients p"
      , "is no relation of the interpretation" )
    ; ( "a relation of the signature that is no table of the interpretation"
      , "SELECT COUNT(*) FROM patient p"
      , "is no relation of the interpretation" )
    ]
  in
  let failures =
    Stdlib.List.filter_map
      (fun (interpretation, label, sql, e) ->
         match Elaboration.elaborate ?interpretation sql with
         | Ok e' when e' = e -> None
         | Ok _ -> Some (label ^ ": elaborated into another expression")
         | Error f -> Some (label ^ ": rejected, " ^ f.Elaboration.message))
      (Stdlib.List.map (fun (l, s, e) -> None, l, s, e) accepted
       @ Stdlib.List.map (fun (l, s, e) -> Some interpretation, l, s, e) interpreted)
    @ Stdlib.List.filter_map
        (fun (interpretation, label, sql, part) ->
           match Elaboration.elaborate ?interpretation sql with
           | Ok _ -> Some (label ^ ": elaborated, and must be rejected")
           | Error f when contains f.Elaboration.message part -> None
           | Error f ->
             Some
               (label
                ^ ": rejected with \""
                ^ f.Elaboration.message
                ^ "\", which does not say \""
                ^ part
                ^ "\""))
        (Stdlib.List.map (fun (l, s, p) -> None, l, s, p) rejected
         @ Stdlib.List.map
             (fun (l, s, p) -> Some interpretation, l, s, p)
             interpreted_rejected)
  in
  Stdlib.List.iter (fun f -> prerr_endline ("failed: " ^ f)) failures;
  if failures <> []
  then exit 1
  else
    print_endline
      (Printf.sprintf
         "elaboration_test: %d cases passed"
         (Stdlib.List.length accepted
          + Stdlib.List.length rejected
          + Stdlib.List.length interpreted
          + Stdlib.List.length interpreted_rejected))
;;

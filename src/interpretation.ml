(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* An interpretation read from a file of JSON: where each relation of a
   signature is found in one database, written once for a layout of storage.

   { "namespace": "public",
     "relations": [
       { "name": "condition", "table": "condition" },
       ... ] }

   Every relation is a table or a view of the one namespace, under the name
   given as [table]. Elaboration reads the tables of a query through it, and
   a query runs with that namespace as its search path. Trusted code: a
   wrong pair here makes a check speak of another relation than the one that
   the query reads. Whether each [name] is a relation of the signature is
   not asked here: a scan of a relation that the signature does not declare
   is an obstruction of the check. *)

open Yojson.Safe.Util

(* An interpretation: the namespace of the tables, and each table with the
   relation of the signature that it holds. *)
type t =
  { namespace : string
  ; tables : (string * string) list
  }

(* The interpretation that a file declares. The namespace is a plain name in
   lower case, since it is handed to PostgreSQL as the search path of the
   connection. No table is named twice. No table is named [pg_...]:
   PostgreSQL looks in its catalog, all of whose relations are so named,
   before it looks in the search path, so such a table would be read from
   the catalog.
   [path] is the file. Returns [Ok] of the interpretation, or [Error] of a
   message that says what is wrong, or why the file was not read. *)
let read path =
  try
    let json = Yojson.Safe.from_file path in
    let namespace = member "namespace" json |> to_string in
    let plain =
      namespace <> ""
      && (not (namespace.[0] >= '0' && namespace.[0] <= '9'))
      && String.for_all
           (fun c -> (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '_')
           namespace
    in
    if not plain
    then failwith ("the namespace " ^ namespace ^ " is not a plain name in lower case");
    let tables =
      member "relations" json
      |> to_list
      |> List.map (fun r -> member "table" r |> to_string, member "name" r |> to_string)
    in
    List.iteri
      (fun i (table, _) ->
         if String.starts_with ~prefix:"pg_" table
         then failwith ("table " ^ table ^ ": a name of the catalog of PostgreSQL");
         if List.exists (fun (t, _) -> t = table) (List.filteri (fun j _ -> j < i) tables)
         then failwith ("table " ^ table ^ ": named twice"))
      tables;
    Ok { namespace; tables }
  with
  | Failure message -> Error message
  | Sys_error message -> Error message
  | Yojson.Json_error message -> Error ("not JSON: " ^ message)
  | Type_error (message, _) -> Error ("a field of the wrong form: " ^ message)
;;

(* The relation that a table of a query holds.
   [interpretation] is the interpretation, [namespace] the namespace written
   before the table in the query, if one is, and [table] the table. Returns
   [Some] of the relation, or [None] when the namespace is another one or
   the interpretation names no such table. *)
let find interpretation namespace table =
  match namespace with
  | Some n when n <> interpretation.namespace -> None
  | _ -> List.assoc_opt table interpretation.tables
;;

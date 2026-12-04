(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The extraction plugin ships with Rocq in [Corelib], apart from its
 * standard library, so loading it brings in nothing but the command.
 *)
From Corelib Require Extraction.
From JW Require Import Coding.All.
From JW Require Import Types.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.
From Clearwater Require Import Signature.
From Clearwater Require Import Expression.
From Clearwater Require Import Noninterference.

(* Each name below is a module, and also the prefix of the abbreviation of
 * the same name inside it, as [Value.Value]; extraction warns of the two
 * readings and takes the module, which is the one meant.
 *)
Set Warnings "-extraction-ambiguous-name".

(* The files land beside this one in the build directory, which is where dune
 * looks for them; extraction warns that it chose that directory by default.
 *)
Set Warnings "-extraction-default-directory".

Extraction Language OCaml.

(* Five types become their OCaml counterparts, as in JW's own extraction.
 * Each mapping is trusted: the constructors are paired with the OCaml ones
 * by position, in the order the [Inductive] declares them, and nothing
 * checks the pairing. [Option] declares [None] first. A wrong order for
 * [Option], [Product] or [List] fails to compile, the arities differing;
 * for [Bool] it would compile and swap [true] and [false], which the test
 * beside this file would catch, since the check answers by a [Bool].
 *)
Extract Inductive JW.Types.Base.Bool.Bool.T             => "bool"   [ "true" "false" ].
Extract Inductive JW.Types.Former.Option.Option.T       => "option" [ "None" "Some" ].
Extract Inductive JW.Types.Former.Product.Product.T     => "( * )"  [ "(,)" ].
Extract Inductive JW.Types.Former.Result.Result.T       => "result" [ "Ok" "Error" ].
Extract Inductive JW.Types.Collection.List.List.T       => "list"   [ "[]" "(::)" ].

(* The modules of the checker, and the modules of JW whose values a caller
 * builds at its border: the text of a name, the bytes it is spelled from,
 * the map that holds a signature, and the rational that an integer written
 * in a query stands for. What they need comes along into the same file.
 * The proofs are erased.
 *)
Extraction "Clearwater.ml"
  JW.Coding.Machine.Bit.Bit
  JW.Coding.Machine.Byte.Byte
  JW.Coding.Text.Ascii.Ascii
  JW.Types.Collection.Map.Map
  JW.Types.Number.Rational.Rational.Fast.convert.from.bin.signed
  Clearwater.Value.Value
  Clearwater.Value.Attribute
  Clearwater.Predicate.Operand
  Clearwater.Predicate.Comparator
  Clearwater.Predicate.Predicate
  Clearwater.Signature.Signature
  Clearwater.Expression.Aggregator
  Clearwater.Expression.Expression
  Clearwater.Noninterference.Noninterference.

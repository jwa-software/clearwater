(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.All.
From Principia Require Import Coding.Text.All.
From Clearwater Require Import Value.
From Clearwater Require Import Predicate.
From Clearwater Require Import Signature.
From Clearwater Require Import Expression.
From Clearwater Require Import Database.
From Clearwater Require Import Aggregation.

Local Unset Elimination Schemes.

Local Open Scope principia_container_scope.

(* The first property: a query does not depend on the records that a
 * signature calls invalid. This file holds what stands in its way and the
 * check that finds it.
 *)
Module Noninterference. (* Noninterference *)

Module Obstruction. (* Noninterference.Obstruction *)

(* What stands in the way of the first property. [UnguardedScan r a]: the
 * scan of the relation [r] under the alias [a] is not directly under a
 * filter that keeps only its valid records. [UndeclaredRelation r]: the
 * signature declares no relation [r], so nothing is known of which of its
 * records are valid.
 *)
(* Noninterference.Obstruction.T *)
Inductive T : Type :=
  | UnguardedScan      : Ascii.String -> Ascii.String -> T
  | UndeclaredRelation : Ascii.String -> T.

Abbreviation Obstruction := T.

End Obstruction. (* Noninterference.Obstruction *)

Abbreviation Obstruction := Obstruction.T.

(* Every obstruction to the first property in an expression, in one pass.
 * A scan of a relation whose signature gives a predicate of validity must
 * stand directly under a filter that has every conjunct of that predicate,
 * read at the alias of the scan, among its own conjuncts. The two are
 * compared conjunct by conjunct because a validity is often a conjunction,
 * as two statuses excluded each by [IS DISTINCT FROM] so that a record with
 * no status still counts, and the conjuncts of a filter are taken apart,
 * so a conjunction is never one of them whole. Only the filter directly
 * above the scan counts, which can reject a query and never admits one
 * wrongly. A scan of
 * a relation all of whose records count needs no filter. The case of a scan
 * is written twice, once bare and once under a filter, so that no helper is
 * needed.
 * [s] is the signature and [e] the expression. Returns the obstructions,
 * left to right; the empty list when there is none.
 *)
(* Noninterference.obstructions *)
(* [Signature -> Expression -> List Obstruction] *)
Fixpoint obstructions (s : Signature) (e : Expression) {struct e} : List Obstruction :=
  match e with
  | Expression.Scan r a =>
      match Signature.find r s with
      | None     => (Obstruction.UndeclaredRelation r :: [])%list
      | Some rel =>
          match Signature.Relation.validity rel with
          | None   => []%list
          | Some _ => (Obstruction.UnguardedScan r a :: [])%list
          end
      end
  | Expression.Filter p e' =>
      match e' with
      | Expression.Scan r a =>
          match Signature.find r s with
          | None     => (Obstruction.UndeclaredRelation r :: [])%list
          | Some rel =>
              match Signature.Relation.validity rel with
              | None   => []%list
              | Some v =>
                  match List.fold.right
                          (fun (w : Predicate) (all : Bool) .
                             (List.test.member w (Predicate.conjuncts p) && all)%bool)
                          true
                          (Predicate.conjuncts (Predicate.set_alias a v)) with
                  | true  => []%list
                  | false => (Obstruction.UnguardedScan r a :: [])%list
                  end
              end
          end
      | _ => obstructions s e'
      end
  | Expression.Join _ _ e1 e2 =>
      (obstructions s e1 ++ obstructions s e2)%list
  | Expression.Aggregate _ _ e' =>
      obstructions s e'
  | Expression.Project _ e' =>
      obstructions s e'
  | Expression.Distinct e' =>
      obstructions s e'
  | Expression.SemiJoin _ _ e1 e2 =>
      (obstructions s e1 ++ obstructions s e2)%list
  | Expression.LeftJoin _ _ e1 e2 =>
      (obstructions s e1 ++ obstructions s e2)%list
  end.

(* Factorization through the valid part: an expression in which the check
 * finds no obstruction computes the same relation on a database as on its
 * valid part, so the records that the signature calls invalid make no
 * difference to it. It holds in every semiring, commutative or not, for every database
 * whether its keys hold or not, and for every meaning of aggregation that
 * gives coinciding results on coinciding relations. A database and a
 * signature must name their attributes as their relations are named; a
 * tuple with an attribute of another alias before one of its own could be
 * invalid as stored and pass the filter of a scan. The one step that is not
 * a congruence is a scan under a filter that holds the validity: there the
 * filter is true only where the validity is, so multiplying by the validity
 * changes nothing.
 *)
(* Noninterference.factorization *)
Theorem factorization
  : forall {K : Type} {C : Comparable K}
      {plus : K -> K -> K} {zero : K} {times : K -> K -> K} {one : K}
      {S : Semi.Ring plus zero times one}
      (aggregate
        : List Attribute -> List Aggregator -> Database.Relation.T K -> Database.Relation.T K)
      (s : Signature) (d : Database K) (e : Expression),
      (forall (ks : List Attribute) (gs : List Aggregator) (m1 : Database.Relation.T K)
         (m2 : Database.Relation.T K),
         Map.Sorted.Annotated.Coincident zero m1 m2 ->
         Map.Sorted.Annotated.Coincident zero (aggregate ks gs m1) (aggregate ks gs m2)) ->
      Signature.Aliased s -> Database.Aliased zero d ->
      obstructions s e = []%list ->
      Map.Sorted.Annotated.Coincident zero
        (Expression.evaluate plus zero times one aggregate d e)
        (Expression.evaluate plus zero times one aggregate
          (Database.valid_part zero times one s d) e).
Proof.
  intros K C plus zero times one S aggregate s d e hagg hsig hdb.
  match &e with
  | Scan r a
  | Filter p (e' by IH)
  | Join a b (e1 by IH1) (e2 by IH2)
  | Aggregate ks gs (e' by IH)
  | Project b (e' by IH)
  | Distinct (e' by IH)
  | SemiJoin a b (e1 by IH1) (e2 by IH2)
  | LeftJoin a b (e1 by IH1) (e2 by IH2)
  end per Expression.induction.
  - (* A bare scan: its relation has no validity, so the valid part keeps it
     * whole. *)
    intro h.
    simpl in &h.
    match (Signature.find &r &s) with | | rel end |- ef.
    + ex &h quodlibet.
    + match (Signature.Relation.validity &rel) with | | v end |- ev.
      * lemma c
          : Map.Sorted.Annotated.Coincident &zero (&d &r)
              (Database.valid_part &zero &times &one &s &d &r).
        { simpl Database.valid_part in |- *.
          leibniz &ef in |- *.
          simpl in |- *.
          leibniz &ev in |- *.
          ipso (Map.Sorted.Annotated.coincidence.reflexivity _ _). }
        ipso (Map.Sorted.Annotated.pushing.forward.congruence _ _ _ &c).
      * ex &h quodlibet.
  - intro h.
    match &e' with
    | r a
    | p' e''
    | a b e1 e2
    | ks gs e''
    | b e''
    | e''
    | a b e1 e2
    | a b e1 e2
    end.
    + simpl in &h.
      match (Signature.find &r &s) with | | rel end |- ef.
      * ex &h quodlibet.
      * match (Signature.Relation.validity &rel) with | | v end |- ev.
        -- lemma c
             : Map.Sorted.Annotated.Coincident &zero (&d &r)
                 (Database.valid_part &zero &times &one &s &d &r).
           { simpl Database.valid_part in |- *.
             leibniz &ef in |- *.
             simpl in |- *.
             leibniz &ev in |- *.
             ipso (Map.Sorted.Annotated.coincidence.reflexivity _ _). }
           ipso
             (Map.Sorted.Annotated.scaling.congruence _ _ _
               (Map.Sorted.Annotated.pushing.forward.congruence _ _ _ &c)).
        -- match
             (List.fold.right
               (fun (w : Predicate) (all : Bool) .
                  (List.test.member w (Predicate.conjuncts &p) && all)%bool)
               true
               (Predicate.conjuncts (Predicate.set_alias &a &v)))
           with | | end |- hf.
           ++ (* The guarded scan. At a tuple [u] of the result both sides
               * are the indicator of [p] at [u] times a sum over the
               * records [k] of [r] that the scan sends to [u]. Where [p] is
               * false both are [zero]; where it is true, each conjunct of the
               * validity at [a] is a conjunct of [p] and so true at [u], so
               * the validity is true of [k] and its indicator is [one]. *)
              lemma vp
                : Database.valid_part &zero &times &one &s &d &r
                  = Map.Sorted.Annotated.scale &times (Predicate.indicator &zero &one &v) (&d &r).
              { simpl Database.valid_part in |- *.
                leibniz &ef in |- *.
                simpl in |- *.
                leibniz &ev in |- *.
                ipso (refl _). }
              lemma member
                : forall (l : List Predicate),
                    List.fold.right
                      (fun (w : Predicate) (all : Bool) .
                         (List.test.member w (Predicate.conjuncts &p) && all)%bool)
                      true l = true ->
                    forall (w : Predicate), l contains_member w ->
                      List.test.member w (Predicate.conjuncts &p) = true.
              { intro l.
                match &l with | | x (l' by IHl) end per List.induction.
                - intros hl w m.
                  simpl in &m.
                  ex &m quodlibet.
                - intros hl w m.
                  simpl in &hl.
                  modus aequans (Bool.conjunction.truth.specification _ _), &hl |- hx.
                  match &hx with | hx1 hx2 end.
                  simpl in &m.
                  match &m with | e0 | m' end.
                  + leibniz &e0 in |- *.
                    ipso &hx1.
                  + ipso (&IHl &hx2 &w &m'). }
              simpl Map.Sorted.Annotated.Coincident in |- *.
              intro u.
              lemma n1
                : forall (d' : Database K),
                    Map.Sorted.Annotated.annotation &zero &u
                      (Expression.evaluate &plus &zero &times &one &aggregate d'
                        (Expression.Filter &p (Expression.Scan &r &a)))
                    = &times (Predicate.indicator &zero &one &p &u)
                        (Map.Sorted.Annotated.sum &plus &zero
                          (Map.Sorted.Annotated.scale &times
                            (fun (k : Tuple) .
                               Support.iverson &zero &one
                                 (Ordered.equal_to Tuple.compare (Tuple.set_alias &a k) &u))
                            (d' &r))).
              { intro d'.
                let proof e1
                  := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                       &plus &zero &times &one &S
                       (Predicate.indicator &zero &one &p) &u
                       (Map.Sorted.Annotated.push.forward &plus &zero Tuple.compare
                         (Tuple.set_alias &a) (&d' &r))).
                let proof e2
                  := (@Map.Sorted.Annotated.pushing.forward.specification _ _ _ _ Tuple.compare _ _
                       &plus &zero &times &one &S
                       (Tuple.set_alias &a) (&d' &r) &u).
                leibniz &e2 in &e1.
                ipso &e1. }
              leibniz (&n1 &d), (&n1 (Database.valid_part &zero &times &one &s &d)) in |- *.
              leibniz &vp in |- *.
              simpl Predicate.indicator in |- *.
              lemma zero_left : forall (x : K), &times &zero x = &zero.
              { intro x.
                match (@Semi.Ring.annihilation _ &plus &zero &times &one &S &x) with | z _ end.
                ipso &z. }
              lemma zero_right : forall (x : K), &times x &zero = &zero.
              { intro x.
                match (@Semi.Ring.annihilation _ &plus &zero &times &one &S &x) with | _ z end.
                ipso &z. }
              lemma one_left : forall (x : K), &times &one x = x.
              { intro x.
                match (@Monoid.identity _ &times &one _ &x) with | o _ end.
                ipso &o. }
              match (Kleene3.test.true (Predicate.evaluate &p &u)) with | | end |- hb.
              ** simpl Support.iverson in |- *.
                 lemma coinc
                   : Map.Sorted.Annotated.Coincident &zero
                       (Map.Sorted.Annotated.scale &times
                         (fun (k : Tuple) .
                            Support.iverson &zero &one
                              (Ordered.equal_to Tuple.compare (Tuple.set_alias &a k) &u))
                         (&d &r))
                       (Map.Sorted.Annotated.scale &times
                         (fun (k : Tuple) .
                            Support.iverson &zero &one
                              (Ordered.equal_to Tuple.compare (Tuple.set_alias &a k) &u))
                         (Map.Sorted.Annotated.scale &times
                           (Predicate.indicator &zero &one &v) (&d &r))).
                 { simpl Map.Sorted.Annotated.Coincident in |- *.
                   intro k.
                   let proof s1
                     := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                          &plus &zero &times &one &S
                          (fun (k0 : Tuple) .
                             Support.iverson &zero &one
                               (Ordered.equal_to Tuple.compare (Tuple.set_alias &a k0) &u))
                          &k (&d &r)).
                   let proof s2
                     := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                          &plus &zero &times &one &S
                          (fun (k0 : Tuple) .
                             Support.iverson &zero &one
                               (Ordered.equal_to Tuple.compare (Tuple.set_alias &a k0) &u))
                          &k
                          (Map.Sorted.Annotated.scale &times
                            (Predicate.indicator &zero &one &v) (&d &r))).
                   let proof s3
                     := (@Map.Sorted.Annotated.scaling.specification _ _ _ _ _
                          &plus &zero &times &one &S
                          (Predicate.indicator &zero &one &v) &k (&d &r)).
                   leibniz &s1, &s2 in |- *.
                   leibniz &s3 in |- *.
                   simpl in |- *.
                   match (Ordered.equal_to Tuple.compare (Tuple.set_alias &a &k) &u) with | | end |- hk.
                   - simpl Support.iverson in |- *.
                     let proof keq
                       := (modus aequans
                            (@Ordered.comparison.equality.reflection _ Tuple.compare _ _
                              (Tuple.set_alias &a &k) &u),
                            &hk).
                     match (&hdb &r &k) with | hk' | hz end.
                     + let proof hv := (&hsig &r &rel &v &ef &ev).
                       let proof ren := (Predicate.evaluation.renaming &r &a &v &k &hv &hk').
                       lemma all
                         : forall (w : Predicate),
                             Predicate.conjuncts (Predicate.set_alias &a &v) contains_member w ->
                             Kleene3.test.true (Predicate.evaluate w &u) = true.
                       { intros w m.
                         let proof hm := (&member _ &hf &w &m).
                         lemma am : Assert (List.test.member &w (Predicate.conjuncts &p)).
                         { leibniz &hm in |- *.
                           simpl in |- *.
                           ipso I. }
                         let proof cm
                           := (modus aequans
                                (List.membership.reflection &w (Predicate.conjuncts &p)), &am).
                         ipso ((modus aequans (Predicate.evaluation.conjuncts &p &u), &hb) &w &cm). }
                       let proof tu
                         := (modus aequans
                              (Predicate.evaluation.conjuncts (Predicate.set_alias &a &v) &u),
                              &all).
                       leibniz <- &keq in &tu.
                       leibniz &ren in &tu.
                       simpl Predicate.indicator in |- *.
                       leibniz &tu in |- *.
                       simpl Support.iverson in |- *.
                       ipso (congru (&times &one), (symm (&one_left _))).
                     + leibniz &hz in |- *.
                       leibniz (&zero_right (Predicate.indicator &zero &one &v &k)) in |- *.
                       quod idem est.
                   - simpl Support.iverson in |- *.
                     ipso (trans (&zero_left _), (symm (&zero_left _))). }
                 ipso (congru (&times &one), (Map.Sorted.Annotated.sum.congruence _ _ &coinc)).
              ** simpl Support.iverson in |- *.
                 ipso (trans (&zero_left _), (symm (&zero_left _))).
           ++ ex &h quodlibet.
    + lemma h' : obstructions &s (Expression.Filter &p' &e'') = []%list.
      { ipso &h. }
      ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ (&IH &h')).
    + lemma h' : obstructions &s (Expression.Join &a &b &e1 &e2) = []%list.
      { ipso &h. }
      ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ (&IH &h')).
    + lemma h' : obstructions &s (Expression.Aggregate &ks &gs &e'') = []%list.
      { ipso &h. }
      ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ (&IH &h')).
    + lemma h' : obstructions &s (Expression.Project &b &e'') = []%list.
      { ipso &h. }
      ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ (&IH &h')).
    + lemma h' : obstructions &s (Expression.Distinct &e'') = []%list.
      { ipso &h. }
      ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ (&IH &h')).
    + lemma h' : obstructions &s (Expression.SemiJoin &a &b &e1 &e2) = []%list.
      { ipso &h. }
      ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ (&IH &h')).
    + lemma h' : obstructions &s (Expression.LeftJoin &a &b &e1 &e2) = []%list.
      { ipso &h. }
      ipso (Map.Sorted.Annotated.scaling.congruence _ _ _ (&IH &h')).
  - intro h.
    simpl in &h.
    match (obstructions &s &e1) with | | o l end |- h1.
    + simpl in &h.
      ipso
        (Map.Sorted.Annotated.scaling.congruence _ _ _
          (Map.Sorted.Annotated.convolution.congruence _ _ _ _ _ (&IH1 (refl _)) (&IH2 &h))).
    + simpl in &h.
      ex &h quodlibet.
  - intro h.
    lemma h' : obstructions &s &e' = []%list.
    { ipso &h. }
    ipso (&hagg &ks &gs _ _ (&IH &h')).
  - intro h.
    lemma h' : obstructions &s &e' = []%list.
    { ipso &h. }
    ipso (Map.Sorted.Annotated.pushing.forward.congruence _ _ _ (&IH &h')).
  - intro h.
    lemma h' : obstructions &s &e' = []%list.
    { ipso &h. }
    let proof z
      := (modus aequans
           (@Support.indicator.specification _ &plus &zero &times &one &S &C &zero),
           (Identity.reflexivity &zero)).
    ipso (Map.Sorted.Annotated.mapping.congruence _ _ _ _ _ &z (&IH &h')).
  - intro h.
    simpl in &h.
    match (obstructions &s &e1) with | | o l end |- h1.
    + simpl in &h.
      ipso (Database.Relation.semijoin.congruence &a &b _ _ _ _ (&IH1 (refl _)) (&IH2 &h)).
    + simpl in &h.
      ex &h quodlibet.
  - intro h.
    simpl in &h.
    match (obstructions &s &e1) with | | o l end |- h1.
    + simpl in &h.
      ipso (Database.Relation.left_join.congruence &a &b _ _ _ _ (&IH1 (refl _)) (&IH2 &h)).
    + simpl in &h.
      ex &h quodlibet.
Qed.

(* Noninterference: two databases whose valid parts coincide give coinciding
 * results to an expression in which the check finds no obstruction. No
 * record that the signature calls invalid, added or taken away in any
 * number, changes what such an expression computes, and the databases need
 * not satisfy their keys. In the natural numbers, where an annotation is a
 * count, this is the property for queries that count. It follows from the
 * factorization on each side and from congruence between the valid parts.
 *)
(* Noninterference.invariance *)
Theorem invariance
  : forall {K : Type} {C : Comparable K}
      {plus : K -> K -> K} {zero : K} {times : K -> K -> K} {one : K}
      {S : Semi.Ring plus zero times one}
      (aggregate
        : List Attribute -> List Aggregator -> Database.Relation.T K -> Database.Relation.T K)
      (s : Signature) (d1 : Database K) (d2 : Database K) (e : Expression),
      (forall (ks : List Attribute) (gs : List Aggregator) (m1 : Database.Relation.T K)
         (m2 : Database.Relation.T K),
         Map.Sorted.Annotated.Coincident zero m1 m2 ->
         Map.Sorted.Annotated.Coincident zero (aggregate ks gs m1) (aggregate ks gs m2)) ->
      Signature.Aliased s -> Database.Aliased zero d1 -> Database.Aliased zero d2 ->
      obstructions s e = []%list ->
      Database.Coincident zero
        (Database.valid_part zero times one s d1) (Database.valid_part zero times one s d2) ->
      Map.Sorted.Annotated.Coincident zero
        (Expression.evaluate plus zero times one aggregate d1 e)
        (Expression.evaluate plus zero times one aggregate d2 e).
Proof.
  intros K C plus zero times one S aggregate s d1 d2 e hagg hsig hd1 hd2 h hv.
  ipso
    (Map.Sorted.Annotated.coincidence.transitivity _ _ _ _
      (factorization &aggregate &s &d1 &e &hagg &hsig &hd1 &h)
      (Map.Sorted.Annotated.coincidence.transitivity _ _ _ _
        (Expression.evaluation.congruence &aggregate _ _ &e &hagg &hv)
        (Map.Sorted.Annotated.coincidence.symmetry _ _ _
          (factorization &aggregate &s &d2 &e &hagg &hsig &hd2 &h)))).
Qed.

(* Noninterference for queries that count: in the natural numbers, with
 * the aggregates that SQL computes, two databases whose valid parts
 * coincide give coinciding results to an expression in which the check
 * finds no obstruction. It is [invariance] with the meaning of
 * [Aggregate] fixed, which respects coincidence.
 *)
(* Noninterference.counting *)
Theorem counting
  : forall (s : Signature) (d1 : Database Nat0.Fast) (d2 : Database Nat0.Fast) (e : Expression),
      Signature.Aliased s ->
      Database.Aliased Nat0.Fast.Zero d1 -> Database.Aliased Nat0.Fast.Zero d2 ->
      obstructions s e = []%list ->
      Database.Coincident Nat0.Fast.Zero
        (Database.valid_part Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) s d1)
        (Database.valid_part Nat0.Fast.Zero Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) s d2) ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
          (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d1 e)
        (Expression.evaluate Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
          (Nat0.Fast.Positive Nat.Fast.Unity) Aggregation.evaluate d2 e).
Proof.
  intros s d1 d2 e hsig hd1 hd2 h hv.
  ipso
    (invariance Aggregation.evaluate &s &d1 &d2 &e Aggregation.evaluation.congruence
      &hsig &hd1 &hd2 &h &hv).
Qed.

End Noninterference. (* Noninterference *)

SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

The theorems rest on no axiom. Rocq lists every axiom that a theorem uses,
through every definition and lemma that its proof calls, and says "Closed
under the global context" when there is none. The theorem that invalid
records do not change an expression that the check accepts, in every
semiring, and the same theorem for queries that count, with the aggregates
of SQL, use all the others, so they stand for them; a theorem that leads
to neither gets a line of its own here.

  $ cat > check.v <<'EOF'
  > From Clearwater Require Import Noninterference.
  > Print Assumptions Noninterference.invariance.
  > Print Assumptions Noninterference.counting.
  > EOF
  $ rocq c -noinit -Q ../theories Clearwater check.v
  Closed under the global context
  Closed under the global context

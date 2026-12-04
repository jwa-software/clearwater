SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

The theorems rest on no axiom. Rocq lists every axiom that a theorem uses,
through every definition and lemma that its proof calls, and says "Closed
under the global context" when there is none. The theorem that invalid
records do not change an expression that the check accepts uses all the
others, so it stands for them; a theorem that does not lead to it gets a
line of its own here.

  $ cat > check.v <<'EOF'
  > From Clearwater Require Import Noninterference.
  > Print Assumptions Noninterference.invariance.
  > EOF
  $ rocq c -noinit -Q ../theories Clearwater check.v
  Closed under the global context

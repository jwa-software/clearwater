SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

The command line on a count of conditions coded as type 2 diabetes, with the
grain c.id: one counted row stands for one condition. A condition whose
verification status is refuted does not count, so a scan of condition must
be guarded by that validity. The signature is written here, so that no file
of the repository has to hold JSON.

  $ cat > signature.json <<'EOF'
  > { "relations": [
  >     { "name": "patient", "columns": ["id"], "key": "id" },
  >     { "name": "condition",
  >       "columns": ["id", "patient_id", "verification_status"],
  >       "key": "id",
  >       "validity": "condition.verification_status IS DISTINCT FROM 'refuted'" },
  >     { "name": "condition_coding", "columns": ["condition_id", "system", "code"] } ] }
  > EOF

Without the validity, the count takes refuted conditions too. And
condition_coding has no key, so a condition with two codes is counted twice.
The query is rejected for both; each reason names where it lies.

  $ clearwater check --signature signature.json --grain c.id "SELECT COUNT(*) FROM patient p JOIN condition c ON c.patient_id = p.id JOIN condition_coding cc ON cc.condition_id = c.id WHERE cc.code IN ('E11', '44054006')"
  rejected
    condition as c: its validity, written on c, must be a condition of WHERE; when c is on the right side of a LEFT JOIN, of that join's ON instead
    cc.condition_id is not a key of its side of a JOIN, so a row of the grain can meet several rows there and be counted more than once
  [1]

With the validity written on c, the scan is guarded, and the second reason
stands alone. The query is read from the standard input.

  $ clearwater check --signature signature.json --grain c.id <<'EOF'
  > SELECT COUNT(*) FROM patient p
  > JOIN condition c ON c.patient_id = p.id
  > JOIN condition_coding cc ON cc.condition_id = c.id
  > WHERE cc.code IN ('E11', '44054006')
  >   AND c.verification_status IS DISTINCT FROM 'refuted'
  > EOF
  rejected
    cc.condition_id is not a key of its side of a JOIN, so a row of the grain can meet several rows there and be counted more than once
  [1]

A join that meets one row of the other side keeps the grain: each condition
has one patient, since p.id is the key of patient. Guarded too, the count is
accepted.

  $ clearwater check --signature signature.json --grain c.id "SELECT COUNT(*) FROM patient p JOIN condition c ON c.patient_id = p.id WHERE c.verification_status IS DISTINCT FROM 'refuted'"
  accepted

MAX cannot tell a row met once from one met twice, so the join with
condition_coding does no harm to it.

  $ clearwater check --signature signature.json --grain c.id "SELECT MAX(cc.code) FROM patient p JOIN condition c ON c.patient_id = p.id JOIN condition_coding cc ON cc.condition_id = c.id WHERE c.verification_status IS DISTINCT FROM 'refuted'"
  accepted

A grain that is no column of FROM is rejected, and then no key of the rows
lies inside it either.

  $ clearwater check --signature signature.json --grain o.id "SELECT COUNT(*) FROM patient p"
  rejected
    the grain o.id is not a column of FROM
    the grain and the columns of GROUP BY hold no key of the rows counted, so a row of the grain can be counted more than once
  [1]

Written with EXISTS, the count of patients with type 2 diabetes counts each
patient once, however many conditions and codes match, and the scan of
condition is guarded inside the subquery. It is accepted with the grain p.id.

  $ clearwater check --signature signature.json --grain p.id "SELECT COUNT(*) FROM patient p WHERE EXISTS (SELECT 1 FROM condition c JOIN condition_coding cc ON cc.condition_id = c.id WHERE c.patient_id = p.id AND c.verification_status IS DISTINCT FROM 'refuted' AND cc.code IN ('E11', '44054006'))"
  accepted

COUNT(DISTINCT ...) counts each patient once as well, also within groups.

  $ clearwater check --signature signature.json --grain c.patient_id "SELECT COUNT(DISTINCT c.patient_id) FROM condition c JOIN condition_coding cc ON cc.condition_id = c.id WHERE c.verification_status IS DISTINCT FROM 'refuted' AND cc.code IN ('E11', '44054006')"
  accepted

  $ clearwater check --signature signature.json --grain c.patient_id "SELECT cc.code, COUNT(DISTINCT c.patient_id) FROM condition c JOIN condition_coding cc ON cc.condition_id = c.id WHERE c.verification_status IS DISTINCT FROM 'refuted' GROUP BY cc.code"
  accepted

COUNT of a column counts the rows in which it is not NULL, so over a LEFT
JOIN a patient with no valid condition has the count 0.

  $ clearwater check --signature signature.json --grain c.id "SELECT p.id, COUNT(c.id) FROM patient p LEFT JOIN condition c ON c.patient_id = p.id AND c.verification_status IS DISTINCT FROM 'refuted' GROUP BY p.id"
  accepted

On the right side of a LEFT JOIN the validity belongs in its ON, where it
decides which conditions a patient is joined with. In WHERE it removes rows
after the join: a patient whose conditions are all refuted disappears, so
the result depends on refuted records.

  $ clearwater check --signature signature.json --grain p.id "SELECT p.id, MAX(c.id) FROM patient p LEFT JOIN condition c ON c.patient_id = p.id AND c.verification_status IS DISTINCT FROM 'refuted' GROUP BY p.id"
  accepted

  $ clearwater check --signature signature.json --grain p.id "SELECT p.id, MAX(c.id) FROM patient p LEFT JOIN condition c ON c.patient_id = p.id WHERE c.verification_status IS DISTINCT FROM 'refuted' GROUP BY p.id"
  rejected
    condition as c: its validity, written on c, must be a condition of WHERE; when c is on the right side of a LEFT JOIN, of that join's ON instead
  [1]

A query outside the fragment is rejected with the reason and where it lies.

  $ clearwater check --signature signature.json --grain c.id "SELECT COUNT(*) FROM patient p RIGHT JOIN condition c ON c.patient_id = p.id"
  rejected
    only an inner JOIN and a LEFT JOIN are taken (at byte 21)
  [1]

A grain not of the form ALIAS.COLUMN, and a call without a signature or a
grain, are not a verdict.

  $ clearwater check --signature signature.json --grain id "SELECT COUNT(*) FROM patient p"
  clearwater: the grain id is not of the form ALIAS.COLUMN
  [2]

  $ clearwater check "SELECT COUNT(*) FROM patient p"
  usage: clearwater check --signature FILE [--interpretation FILE] --grain ALIAS.COLUMN [QUERY]
         clearwater run --signature FILE --interpretation FILE --grain ALIAS.COLUMN [--exempt REASON] [QUERY]
         clearwater mcp --signature FILE --interpretation FILE
  [2]

An interpretation says where each relation is found: here every relation is
a table of the namespace public, the tables of the conditions named apart
from their relations.

  $ cat > interpretation.json <<'EOF'
  > { "namespace": "public",
  >   "relations": [
  >     { "name": "patient", "table": "patient" },
  >     { "name": "condition", "table": "conditions" },
  >     { "name": "condition_coding", "table": "condition_codings" } ] }
  > EOF

Through it, the query names the tables, and the check is the same.

  $ clearwater check --signature signature.json --interpretation interpretation.json --grain c.id "SELECT COUNT(*) FROM patient p JOIN public.conditions c ON c.patient_id = p.id WHERE c.verification_status IS DISTINCT FROM 'refuted'"
  accepted

  $ clearwater check --signature signature.json --interpretation interpretation.json --grain c.id "SELECT COUNT(*) FROM patient p JOIN condition c ON c.patient_id = p.id"
  rejected
    the table condition is no relation of the interpretation, whose namespace is public (at byte 36)
  [1]

run runs a query on PostgreSQL only when it is accepted, so a rejected query
needs no database, and run needs an interpretation.

  $ clearwater run --signature signature.json --interpretation interpretation.json --grain c.id "SELECT COUNT(*) FROM patient p JOIN conditions c ON c.patient_id = p.id"
  rejected
    condition as c: its validity, written on c, must be a condition of WHERE; when c is on the right side of a LEFT JOIN, of that join's ON instead
  [1]

  $ clearwater run --signature signature.json --grain c.id "SELECT COUNT(*) FROM patient p"
  usage: clearwater check --signature FILE [--interpretation FILE] --grain ALIAS.COLUMN [QUERY]
         clearwater run --signature FILE --interpretation FILE --grain ALIAS.COLUMN [--exempt REASON] [QUERY]
         clearwater mcp --signature FILE --interpretation FILE
  [2]

A person can let a rejected query run once with --exempt, and must give a
reason; an empty one is no reason.

  $ clearwater run --signature signature.json --interpretation interpretation.json --grain c.id --exempt "  " "SELECT COUNT(*) FROM patient p JOIN conditions c ON c.patient_id = p.id"
  clearwater: an exemption needs a reason
  [2]

Only a query that is one SELECT can be exempted; anything else does not
run, whatever the reason.

  $ clearwater run --signature signature.json --interpretation interpretation.json --grain c.id --exempt "clearing the table" "DELETE FROM patient"
  rejected
    a query is one SELECT, not a DeleteStmt
    not exempted: an exemption is given only to a query that is one SELECT
  [1]

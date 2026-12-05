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
    condition as c: WHERE does not include its validity, written on c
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

A query outside the fragment is rejected with the reason and where it lies.

  $ clearwater check --signature signature.json --grain c.id "SELECT COUNT(*) FROM patient p LEFT JOIN condition c ON c.patient_id = p.id"
  rejected
    only an inner JOIN is taken (at byte 21)
  [1]

A grain not of the form ALIAS.COLUMN, and a call without a signature or a
grain, are not a verdict.

  $ clearwater check --signature signature.json --grain id "SELECT COUNT(*) FROM patient p"
  clearwater: the grain id is not of the form ALIAS.COLUMN
  [2]

  $ clearwater check "SELECT COUNT(*) FROM patient p"
  usage: clearwater check --signature FILE --grain ALIAS.COLUMN [QUERY]
  [2]

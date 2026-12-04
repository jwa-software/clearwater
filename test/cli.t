SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

The command line on a count of conditions coded as type 2 diabetes. A
condition whose verification status is refuted does not count, so a scan
of condition must be guarded by that validity. The signature is written
here, so that no file of the repository has to hold JSON.

  $ cat > signature.json <<'EOF'
  > { "relations": [
  >     { "name": "patient", "columns": ["id"], "key": "id" },
  >     { "name": "condition",
  >       "columns": ["id", "patient_id", "verification_status"],
  >       "key": "id",
  >       "validity": "condition.verification_status IS DISTINCT FROM 'refuted'" },
  >     { "name": "condition_coding", "columns": ["condition_id", "system", "code"] } ] }
  > EOF

Without the validity, the count takes refuted conditions too, and is
rejected; the reason names the scan.

  $ clearwater check --signature signature.json "SELECT COUNT(*) FROM patient p JOIN condition c ON c.patient_id = p.id JOIN condition_coding cc ON cc.condition_id = c.id WHERE cc.code IN ('E11', '44054006')"
  rejected
    condition as c: WHERE does not include its validity, written on c
  [1]

With the validity written on c, it is accepted. The query is read from the
standard input.

  $ clearwater check --signature signature.json <<'EOF'
  > SELECT COUNT(*) FROM patient p
  > JOIN condition c ON c.patient_id = p.id
  > JOIN condition_coding cc ON cc.condition_id = c.id
  > WHERE cc.code IN ('E11', '44054006')
  >   AND c.verification_status IS DISTINCT FROM 'refuted'
  > EOF
  accepted

A query outside the fragment is rejected with the reason and where it lies.

  $ clearwater check --signature signature.json "SELECT COUNT(*) FROM patient p LEFT JOIN condition c ON c.patient_id = p.id"
  rejected
    only an inner JOIN is taken (at byte 21)
  [1]

A call without a signature is not a verdict.

  $ clearwater check "SELECT COUNT(*) FROM patient p"
  usage: clearwater check --signature FILE [QUERY]
  [2]

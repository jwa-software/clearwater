-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

-- Loads the patients that make data wrote into the schema fhir, in the
-- relations that evaluation/signature.json declares, and adds the two
-- hazards that the generator does not write: records marked invalid, and
-- diagnoses with a second coding. make load runs it from the root of the
-- repository, to which the paths of the files are relative, with three
-- variables of psql: seed, and invalid_share and coding_share in percent.
-- The words of a status come from evaluation/statuses.csv and the second
-- codes from evaluation/codings.csv, so that no value is written here.
--
-- A record is chosen by a hash of its whole row and the seed, not by
-- random(), so that the choice depends neither on the order of the rows
-- nor on the session, and two choices made on different rows do not go
-- together. For a 64-bit hash h, abs(h % 100) is spread evenly over 0 to 99
-- and cannot overflow, as abs(h) can.
--
-- The script can be run again: it drops the schema and makes it anew. The
-- relations have no primary key, so that the count of repeated keys at the
-- end checks the data rather than repeats what a constraint ensured.

\set ON_ERROR_STOP on

DROP SCHEMA IF EXISTS fhir CASCADE;
CREATE SCHEMA fhir;

-- The columns of each file, in its order and in lower case. line numbers
-- the rows of a file in their order, and is the key of a relation whose
-- file gives it none.

CREATE TEMPORARY TABLE synthea_patients (
    id text,
    birthdate text,
    deathdate text,
    ssn text,
    drivers text,
    passport text,
    prefix text,
    first text,
    middle text,
    last text,
    suffix text,
    maiden text,
    marital text,
    race text,
    ethnicity text,
    gender text,
    birthplace text,
    address text,
    city text,
    state text,
    county text,
    fips text,
    zip text,
    lat text,
    lon text,
    healthcare_expenses text,
    healthcare_coverage text,
    income text
);

CREATE TEMPORARY TABLE synthea_encounters (
    id text,
    start text,
    stop text,
    patient text,
    organization text,
    provider text,
    payer text,
    encounterclass text,
    code text,
    description text,
    base_encounter_cost text,
    total_claim_cost text,
    payer_coverage text,
    reasoncode text,
    reasondescription text
);

CREATE TEMPORARY TABLE synthea_conditions (
    line bigint GENERATED ALWAYS AS IDENTITY,
    start text,
    stop text,
    patient text,
    encounter text,
    system text,
    code text,
    description text
);

CREATE TEMPORARY TABLE synthea_medications (
    line bigint GENERATED ALWAYS AS IDENTITY,
    start text,
    stop text,
    patient text,
    payer text,
    encounter text,
    code text,
    description text,
    base_cost text,
    payer_coverage text,
    dispenses text,
    totalcost text,
    reasoncode text,
    reasondescription text
);

CREATE TEMPORARY TABLE statuses (relation text, valid text, invalid text);

CREATE TEMPORARY TABLE codings (snomed text, system text, code text, display text);

-- COPY numbers line in the order in which it reads the rows, which is the
-- order of the file.
\copy synthea_patients FROM 'evaluation/data/csv/patients.csv' WITH (FORMAT csv, HEADER true)
\copy synthea_encounters FROM 'evaluation/data/csv/encounters.csv' WITH (FORMAT csv, HEADER true)
\copy synthea_conditions (start, stop, patient, encounter, system, code, description) FROM 'evaluation/data/csv/conditions.csv' WITH (FORMAT csv, HEADER true)
\copy synthea_medications (start, stop, patient, payer, encounter, code, description, base_cost, payer_coverage, dispenses, totalcost, reasoncode, reasondescription) FROM 'evaluation/data/csv/medications.csv' WITH (FORMAT csv, HEADER true)
\copy statuses FROM 'evaluation/statuses.csv' WITH (FORMAT csv, HEADER true)
\copy codings FROM 'evaluation/codings.csv' WITH (FORMAT csv, HEADER true)

CREATE TABLE fhir.patient (id text, birth_date date, gender text);

CREATE TABLE fhir.encounter (id text, patient_id text, class text, status text);

CREATE TABLE fhir.condition (
    id bigint,
    patient_id text,
    encounter_id text,
    onset date,
    verification_status text
);

CREATE TABLE fhir.condition_coding (
    condition_id bigint,
    system text,
    code text,
    display text
);

CREATE TABLE fhir.medication_request (
    id bigint,
    patient_id text,
    encounter_id text,
    code text,
    display text,
    status text
);

INSERT INTO fhir.patient (id, birth_date, gender)
SELECT p.id, p.birthdate::date, p.gender
FROM synthea_patients p;

-- The name of a relation selects its row of statuses: it is the name of the
-- table, written as a string, and not a value of the data.
INSERT INTO fhir.encounter (id, patient_id, class, status)
SELECT e.id, e.patient, e.encounterclass,
       CASE WHEN abs(hashtextextended(e::text, :seed) % 100) < :invalid_share
            THEN s.invalid ELSE s.valid END
FROM synthea_encounters e
JOIN statuses s ON s.relation = 'encounter';

INSERT INTO fhir.condition (id, patient_id, encounter_id, onset, verification_status)
SELECT c.line, c.patient, c.encounter, c.start::date,
       CASE WHEN abs(hashtextextended(c::text, :seed) % 100) < :invalid_share
            THEN s.invalid ELSE s.valid END
FROM synthea_conditions c
JOIN statuses s ON s.relation = 'condition';

-- Every condition keeps the one coding that the generator gave it.
INSERT INTO fhir.condition_coding (condition_id, system, code, display)
SELECT c.line, c.system, c.code, c.description
FROM synthea_conditions c;

-- A second coding goes to a share of the conditions whose code
-- evaluation/codings.csv lists. The hash takes the row of codings as well,
-- so that it does not choose the conditions that were marked invalid.
INSERT INTO fhir.condition_coding (condition_id, system, code, display)
SELECT c.line, k.system, k.code, k.display
FROM synthea_conditions c
JOIN codings k ON k.snomed = c.code
WHERE abs(hashtextextended(c::text || k::text, :seed) % 100) < :coding_share;

INSERT INTO fhir.medication_request (id, patient_id, encounter_id, code, display, status)
SELECT m.line, m.patient, m.encounter, m.code, m.description,
       CASE WHEN abs(hashtextextended(m::text, :seed) % 100) < :invalid_share
            THEN s.invalid ELSE s.valid END
FROM synthea_medications m
JOIN statuses s ON s.relation = 'medication_request';

-- The data against the signature, before anything is measured: repeated is
-- the number of rows beyond the first that share a key, and must be 0;
-- marked is the number of records marked invalid, and added the number of
-- second codings.
\echo patient
SELECT count(*) - count(DISTINCT p.id) AS repeated
FROM fhir.patient p;
\echo encounter
SELECT count(*) - count(DISTINCT e.id) AS repeated,
       count(*) FILTER (WHERE e.status = s.invalid) AS marked
FROM fhir.encounter e
JOIN statuses s ON s.relation = 'encounter';
\echo condition
SELECT count(*) - count(DISTINCT c.id) AS repeated,
       count(*) FILTER (WHERE c.verification_status = s.invalid) AS marked
FROM fhir.condition c
JOIN statuses s ON s.relation = 'condition';
\echo condition_coding
SELECT count(*) - count(DISTINCT cc.condition_id) AS added
FROM fhir.condition_coding cc;
\echo medication_request
SELECT count(*) - count(DISTINCT m.id) AS repeated,
       count(*) FILTER (WHERE m.status = s.invalid) AS marked
FROM fhir.medication_request m
JOIN statuses s ON s.relation = 'medication_request';

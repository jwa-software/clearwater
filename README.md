<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Clearwater
Sound Admission of LLM-Generated SQL by a Certified Checker

A query that a language model writes for a database can run without an error and still return a wrong number. **Clearwater** reads such a query and **accepts it or rejects it; it never changes it.** A query that it accepts is free of two kinds of counting error:

- **a record that the data marks as invalid** (a refuted diagnosis, a cancelled order) cannot change its result;
- **no value of the declared grain** -- what one counted row stands for -- is counted more than once within a group.

A rejection names what stands in the way, so that the query can be written again. The rules that decide are stated in Rocq, on the library [Principia](https://github.com/jwa-software/rocq-principia), and the program that runs is extracted from them to OCaml.

## Build

`make deps` adds the opam repository of jwa-software to the active switch and installs the dependencies into it, among them Rocq 9.3 and Principia; it needs opam 2.2 or later. `make` then builds everything; the other targets are listed at the head of the `Makefile`.

## Evaluation

The recorded runs of the evaluation are in `evaluation/snapshot/`:

- `comparison-seed-1/` and `comparison-seed-2/` compare the semantics with PostgreSQL on random databases and queries (`make record-comparison SEED=1`, and `SEED=2`);
- `corpus/` checks the hand-written queries of `evaluation/questions.json` and runs them on patients that Synthea generates (`make record-corpus`), with the time of each query in `times.txt`.

Each `record.txt` names the machine, the versions, the commit and the command that gives the run again. The record of the corpus also holds the SHA-256 of the files that Synthea wrote, so that data made again can be compared byte for byte. The runs use the PostgreSQL database that libpq's environment names (`PGHOST`, `PGDATABASE`, ...) and drop and make again their own schemas there, `clearwater_comparison` and `fhir`. `make data` needs a JDK, 17 or newer, and `make load` needs `psql`.

## License

Clearwater is licensed under the [PolyForm Noncommercial License 1.0.0](LICENSE): it may be used for any noncommercial purpose. Any commercial use needs a commercial license; write to [licensing@junzhewang.de](mailto:licensing@junzhewang.de).

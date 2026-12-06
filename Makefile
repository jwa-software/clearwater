# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# Build entry points for Clearwater.
#
#   make            check every proof and build the program
#   make test       run the tests
#   make lint       check the opam file
#   make fmt        format the dune and OCaml files
#   make fmt-check  report the files that are not formatted, changing none
#   make clean      remove the build directory
#   make opam       regenerate opam/clearwater.opam from dune-project
#   make deps       add the opam repository of jwa-software to the active
#                   switch and install the dependencies into it
#   make compare    compare the semantics with PostgreSQL on random
#                   databases and queries; the database is the one that
#                   libpq's environment names (PGHOST, PGDATABASE, ...),
#                   and its schema clearwater_comparison is dropped and
#                   made again
#   make record-comparison
#                   run make compare and keep its output, with a record of
#                   the run, in evaluation/results/comparison-seed-N/
#   make data       generate the patients of the evaluation with Synthea,
#                   as CSV in evaluation/data/csv/; needs a JDK, 17 or
#                   newer, and the network the first time
#   make load       load them into the schema fhir of the database that
#                   libpq's environment names, which is dropped and made
#                   again, and add the records marked invalid and the
#                   second codings; needs psql
#   make corpus     check the hand-written queries of evaluation/questions.json
#                   and run them, read-only, on the data that make load loaded;
#                   the time of each goes to evaluation/results/corpus/times.txt
#   make record-corpus
#                   make the data, load it, run make corpus, and keep the
#                   output, with a record of the run, in
#                   evaluation/results/corpus/
#
# The dune commands run under `opam exec`, so that the tools of the active
# switch are used also in a shell with no `opam env`.
OPAM_EXEC := opam exec --

# The seed of the random databases and queries of make compare, how many
# databases, and how many queries on each; each can be set on the command
# line, as make compare SEED=2.
SEED ?= 1
ROUNDS ?= 200
QUERIES ?= 50

# The release of Synthea that make data runs, the SHA-256 of its jar, and
# how many living patients it writes. make data uses SEED as well, for both
# of Synthea's seeds.
SYNTHEA_VERSION := 4.0.0
SYNTHEA_SHA256 := ed43c20ad40ba5c3bc724503a5af032715fe3c491620b766148e7c2361e6ecc1
POPULATION ?= 1000

# The shares, in percent, of the records that make load marks invalid, and
# of the diagnoses listed in evaluation/codings.csv to which it adds a
# second coding. make load uses SEED as well, for the choice of both.
INVALID_SHARE ?= 5
CODING_SHARE ?= 10

.PHONY: build test lint fmt fmt-check clean opam deps compare record-comparison data load \
  corpus record-corpus

build:
	$(OPAM_EXEC) dune build

test:
	$(OPAM_EXEC) dune test

lint:
	opam lint opam/clearwater.opam

fmt:
	$(OPAM_EXEC) dune fmt || $(OPAM_EXEC) dune build @fmt

fmt-check:
	$(OPAM_EXEC) dune build @fmt

clean:
	$(OPAM_EXEC) dune clean

# dune 3.21 provides no @opam alias; the file is built by its path.
opam:
	$(OPAM_EXEC) dune build opam/clearwater.opam

# rocq-principia is not in the default opam repository; jwa-software
# publishes it in its own, where each version names one commit of Principia.
# The install takes rocq-core, rocq-principia at the version that
# dune-project names, pg_query, yojson, and the ocamlformat that .ocamlformat
# pins; --with-dev-setup needs opam 2.2 or later.
#
# pg_query compiles the parser of PostgreSQL 13 that it carries, C written
# before C23. A compiler that reads C23 by default, as GCC 15 and later do,
# takes the declaration [bool (*walker) ()] for a function of no arguments
# and refuses the build; -std=gnu17 makes it read the code as it was
# written. The vendored Makefile adds its own flags to the CFLAGS it is
# given, so this one reaches the compiler.
deps:
	opam repository add jwa-software git+https://github.com/jwa-software/opam-repository.git
	CFLAGS=-std=gnu17 opam install --deps-only --with-dev-setup --yes ./opam/clearwater.opam

compare:
	$(OPAM_EXEC) dune exec test/comparison/comparison.exe -- \
	  --seed $(SEED) --rounds $(ROUNDS) --queries $(QUERIES) \
	  --signature test/comparison/signature.json \
	  --interpretation test/comparison/interpretation.json

# record.txt is written before the run, so that a run that fails keeps it:
# when the run started, on what, with which versions, from which commit and
# whether anything was uncommitted, and the command that gives the run
# again. It names neither the machine nor its user, and no path, which
# would hold the user's name. Its commands are not echoed, since what they
# give is in the file. The version of PostgreSQL is the first line
# of output.txt, read from the server by the comparison. The sub-make is
# silent, so that output.txt holds what the comparison prints and nothing
# else; that is shown when the run ends, whether it fails or not.
record-comparison:
	mkdir -p evaluation/results/comparison-seed-$(SEED)
	@{ \
	  echo "started: $$(date -u '+%Y-%m-%d %H:%M:%S UTC')"; \
	  echo "operating system: $$(uname -sr)"; \
	  echo "processor: $$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -n 1), $$(grep -c '^processor' /proc/cpuinfo) logical processors"; \
	  echo "memory: $$(sed -n 's/^MemTotal:[[:space:]]*//p' /proc/meminfo)"; \
	  echo "Rocq: $$($(OPAM_EXEC) rocq --version | head -n 1)"; \
	  echo "OCaml: $$($(OPAM_EXEC) ocaml -vnum)"; \
	  echo "rocq-principia: $$(opam show rocq-principia --field=installed-version), commit $$(opam show rocq-principia --field=source-hash)"; \
	  echo "commit: $$(git rev-parse HEAD)"; \
	  echo "uncommitted changes: $$(if [ -z "$$(git status --porcelain)" ]; then echo no; else echo yes; fi)"; \
	  echo "seed: $(SEED), rounds: $(ROUNDS), queries: $(QUERIES)"; \
	  echo "command: make record-comparison SEED=$(SEED) ROUNDS=$(ROUNDS) QUERIES=$(QUERIES), with libpq's environment naming the database"; \
	} > evaluation/results/comparison-seed-$(SEED)/record.txt
	$(MAKE) -s --no-print-directory compare \
	  > evaluation/results/comparison-seed-$(SEED)/output.txt \
	  || { cat evaluation/results/comparison-seed-$(SEED)/output.txt; exit 1; }
	cat evaluation/results/comparison-seed-$(SEED)/output.txt

# The jar is fetched once, under another name, and takes its own name only
# when its checksum is right, so that a broken download is never run.
evaluation/data/synthea-$(SYNTHEA_VERSION).jar:
	mkdir -p evaluation/data
	curl --fail --location --output $@.part \
	  https://github.com/synthetichealth/synthea/releases/download/v$(SYNTHEA_VERSION)/synthea-with-dependencies.jar
	echo "$(SYNTHEA_SHA256)  $@.part" | sha256sum --check --quiet
	mv $@.part $@

# Every setting that the output depends on is fixed: both seeds, the date
# that counts as today and the date at which the simulation ends, and one
# thread, since with more the rows come out in another order. The whole
# history of each patient is kept. Four files are written, and nothing in
# FHIR.
data: evaluation/data/synthea-$(SYNTHEA_VERSION).jar
	java -jar $< \
	  -s $(SEED) -cs $(SEED) -r 20260101 -e 20260101 -p $(POPULATION) \
	  --generate.thread_pool_size=1 \
	  --exporter.baseDirectory=evaluation/data/ \
	  --exporter.years_of_history=0 \
	  --exporter.csv.export=true \
	  --exporter.csv.included_files=patients.csv,encounters.csv,conditions.csv,medications.csv \
	  --exporter.fhir.export=false \
	  --exporter.hospital.fhir.export=false \
	  --exporter.practitioner.fhir.export=false \
	  --exporter.metadata.export=false

# -X leaves out the user's ~/.psqlrc, which could change the output.
load:
	psql -X -v ON_ERROR_STOP=1 -v seed=$(SEED) \
	  -v invalid_share=$(INVALID_SHARE) -v coding_share=$(CODING_SHARE) \
	  -f evaluation/load.sql

# The time of the check and of the run of each query goes to
# evaluation/results/corpus/times.txt, apart from what the corpus prints,
# since it differs from run to run.
corpus:
	mkdir -p evaluation/results/corpus
	$(OPAM_EXEC) dune exec evaluation/corpus/corpus.exe -- \
	  --signature evaluation/signature.json \
	  --interpretation evaluation/interpretation.json \
	  --questions evaluation/questions.json \
	  --times evaluation/results/corpus/times.txt

# As record-comparison, with the data made and loaded within the run, so
# that the parameters in record.txt are those of the data that the corpus
# ran on. The SHA-256 of each file that Synthea wrote names the data;
# Synthea's own output is left out, since it holds no number of the run.
# output.txt holds the checks that make load prints, then what the corpus
# prints.
record-corpus:
	mkdir -p evaluation/results/corpus
	@{ \
	  echo "started: $$(date -u '+%Y-%m-%d %H:%M:%S UTC')"; \
	  echo "operating system: $$(uname -sr)"; \
	  echo "processor: $$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -n 1), $$(grep -c '^processor' /proc/cpuinfo) logical processors"; \
	  echo "memory: $$(sed -n 's/^MemTotal:[[:space:]]*//p' /proc/meminfo)"; \
	  echo "Rocq: $$($(OPAM_EXEC) rocq --version | head -n 1)"; \
	  echo "OCaml: $$($(OPAM_EXEC) ocaml -vnum)"; \
	  echo "rocq-principia: $$(opam show rocq-principia --field=installed-version), commit $$(opam show rocq-principia --field=source-hash)"; \
	  echo "Java: $$(java -version 2>&1 | head -n 1)"; \
	  echo "Synthea: $(SYNTHEA_VERSION), jar SHA-256 $(SYNTHEA_SHA256)"; \
	  echo "commit: $$(git rev-parse HEAD)"; \
	  echo "uncommitted changes: $$(if [ -z "$$(git status --porcelain)" ]; then echo no; else echo yes; fi)"; \
	  echo "seed: $(SEED), population: $(POPULATION), invalid share: $(INVALID_SHARE) %, coding share: $(CODING_SHARE) %"; \
	  echo "command: make record-corpus SEED=$(SEED) POPULATION=$(POPULATION) INVALID_SHARE=$(INVALID_SHARE) CODING_SHARE=$(CODING_SHARE), with libpq's environment naming the database"; \
	} > evaluation/results/corpus/record.txt
	$(MAKE) -s --no-print-directory data > /dev/null
	@cd evaluation/data/csv && sha256sum patients.csv encounters.csv conditions.csv \
	  medications.csv >> ../../results/corpus/record.txt
	{ $(MAKE) -s --no-print-directory load && $(MAKE) -s --no-print-directory corpus; } \
	  > evaluation/results/corpus/output.txt \
	  || { cat evaluation/results/corpus/output.txt; exit 1; }
	cat evaluation/results/corpus/output.txt

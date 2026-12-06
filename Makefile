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

.PHONY: build test lint fmt fmt-check clean opam deps compare record-comparison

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

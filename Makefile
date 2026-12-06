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

.PHONY: build test lint fmt fmt-check clean opam deps compare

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

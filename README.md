<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Clearwater
Sound Admission of LLM-Generated SQL by a Certified Checker

A query that a language model writes for a database can run without an error and still return a wrong number. **Clearwater** reads such a query and **accepts it or rejects it; it never changes it.** A query that it accepts is free of two kinds of counting error:

- **a record that the data marks as invalid** (a refuted diagnosis, a cancelled order) cannot change its result;
- **no key of the declared grain** -- what one counted row stands for -- is counted more than once within a group.

A rejection names what stands in the way, so that the query can be written again. The rules that decide are stated in Rocq, on the library [Principia](https://github.com/jwa-software/rocq-principia), and the program that runs is extracted from them to OCaml.

## Build

`make deps` adds the opam repository of jwa-software to the active switch and installs the dependencies into it, among them Rocq 9.3 and Principia; it needs opam 2.2 or later. `make` then builds everything; the other targets are listed at the head of the `Makefile`.

## License

Clearwater is licensed under the [PolyForm Noncommercial License 1.0.0](LICENSE): it may be used for any noncommercial purpose. Any commercial use needs a commercial license; write to [licensing@junzhewang.de](mailto:licensing@junzhewang.de).

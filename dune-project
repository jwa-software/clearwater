(lang dune 3.21)
(using rocq 0.11)

(name clearwater)
(version 0.1.0)
(generate_opam_files true)
(opam_file_location inside_opam_directory)
(formatting (enabled_for dune ocaml))

(source (github jwa-software/clearwater))
(license PolyForm-Noncommercial-1.0.0)
(authors "Junzhe Wang")
(maintainers "Junzhe Wang <research@junzhewang.de>")

(package
 (name clearwater)
 (synopsis "A certified checker that accepts or rejects SQL written by a language model")
 (description
  "Clearwater reads a SQL query and accepts it or rejects it; it never changes it. A query that it accepts is free of two kinds of counting error: a record that the data marks as invalid cannot change its result, and no key of the declared grain is counted more than once within a group. The checker is written in Rocq on the Principia library and extracted to OCaml.")
 (depends
  (rocq-core (and (>= 9.3) (< 9.4~)))
  (rocq-principia (= 0.19.1))
  (pg_query (= 0.9.8))
  (postgresql (= 5.4.0))
  (yojson (>= 2.0))
  (ocamlformat (and :with-dev-setup (= 0.30.0))))
 (tags (rocq "logpath:Clearwater")))

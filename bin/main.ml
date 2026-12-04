(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The executable [clearwater]; [Cli.main] does the work. *)
let () = exit (Clearwater_trusted.Cli.main Sys.argv)

(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.fib.thm_5_source_ok_def.
Require turtle.compat.sail.riscv.examples.fib.thm_5_source_ok_proof.

Theorem thm_5_source_ok :
        thm_5_source_ok_def.
Proof.
exact @thm_5_source_ok_proof.thm_5_source_ok_proof.
Qed.
Print Assumptions thm_5_source_ok.

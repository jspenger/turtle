(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.fib.thm_3_def.
Require turtle.compat.sail.riscv.examples.fib.thm_3_proof.

Theorem thm_3 :
        thm_3_def.
Proof.
exact @thm_3_proof.thm_3_proof.
Qed.
Print Assumptions thm_3.

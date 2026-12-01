(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.fib.thm_1_def.
Require turtle.compat.sail.riscv.examples.fib.thm_1_proof.

Theorem thm_1 :
        thm_1_def.
Proof.
exact @thm_1_proof.thm_1_proof.
Qed.
Print Assumptions thm_1.

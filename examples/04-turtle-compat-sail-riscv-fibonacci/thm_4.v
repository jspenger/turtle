(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.fib.thm_4_def.
Require turtle.compat.sail.riscv.examples.fib.thm_4_proof.

Theorem thm_4 :
        thm_4_def.
Proof.
exact @thm_4_proof.thm_4_proof.
Qed.
Print Assumptions thm_4.

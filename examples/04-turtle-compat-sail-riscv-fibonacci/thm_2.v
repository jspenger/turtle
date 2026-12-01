(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.fib.thm_2_def.
Require turtle.compat.sail.riscv.examples.fib.thm_2_proof.

Theorem thm_2_1 :
        thm_2_1_def.
Proof.
exact @thm_2_proof.thm_2_1_proof.
Qed.
Print Assumptions thm_2_1.

Theorem thm_2_2 :
        thm_2_2_def.
Proof.
exact @thm_2_proof.thm_2_2_proof.
Qed.
Print Assumptions thm_2_2.

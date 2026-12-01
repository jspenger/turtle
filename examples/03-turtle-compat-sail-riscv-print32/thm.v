(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.print32.thm_def.
Require turtle.compat.sail.riscv.examples.print32.thm_proof.

Theorem thm_1 :
        thm_1_def.
Proof.
exact @thm_proof.thm_1_proof.
Qed.
Print Assumptions thm_1.

Theorem thm_2 :
        thm_2_def.
Proof.
exact @thm_proof.thm_2_proof.
Qed.
Print Assumptions thm_2.

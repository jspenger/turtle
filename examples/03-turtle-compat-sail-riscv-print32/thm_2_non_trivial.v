(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.print32.thm_2_non_trivial_def.
Require turtle.compat.sail.riscv.examples.print32.thm_2_non_trivial_proof.

Theorem thm_2_non_trivial_1 :
        thm_2_non_trivial_1_def.
Proof.
exact @thm_2_non_trivial_proof.thm_2_non_trivial_1_proof.
Qed.
Print Assumptions thm_2_non_trivial_1.

Theorem thm_2_non_trivial_2 :
        thm_2_non_trivial_2_def.
Proof.
exact @thm_2_non_trivial_proof.thm_2_non_trivial_2_proof.
Qed.
Print Assumptions thm_2_non_trivial_2.

Theorem thm_2_termination_1 :
        thm_2_termination_1_def.
Proof.
exact @thm_2_non_trivial_proof.thm_2_termination_1_proof.
Qed.
Print Assumptions thm_2_termination_1.

Theorem thm_2_termination_2 :
        thm_2_termination_2_def.
Proof.
exact @thm_2_non_trivial_proof.thm_2_termination_2_proof.
Qed.
Print Assumptions thm_2_termination_2.

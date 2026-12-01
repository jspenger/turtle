(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.fib.thm_7_non_trivial_def.
Require turtle.compat.sail.riscv.examples.fib.thm_7_non_trivial_proof.

Theorem thm_7_non_trivial :
        thm_7_non_trivial_def.
Proof.
exact @thm_7_non_trivial_proof.thm_7_non_trivial_proof.
Qed.
Print Assumptions thm_7_non_trivial.

Theorem thm_7_non_trivial_2 :
        thm_7_non_trivial_2_def.
Proof.
exact @thm_7_non_trivial_proof.thm_7_non_trivial_2_proof.
Qed.
Print Assumptions thm_7_non_trivial_2.

Theorem thm_7_termination :
        thm_7_termination_def.
Proof.
exact @thm_7_non_trivial_proof.thm_7_termination_proof.
Qed.
Print Assumptions thm_7_termination.

Theorem thm_7_termination_2 :
        thm_7_termination_2_def.
Proof.
exact @thm_7_non_trivial_proof.thm_7_termination_2_proof.
Qed.
Print Assumptions thm_7_termination_2.

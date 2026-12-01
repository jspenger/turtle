(* SPDX-License-Identifier: NoAssertionLicense *)

Require Export turtle.compat.sail.riscv.examples.fib.thm_6_stack_ok_def.
Require turtle.compat.sail.riscv.examples.fib.thm_6_stack_ok_proof.

Theorem thm_6_stack_ok :
        thm_6_stack_ok_def.
Proof.
exact @thm_6_stack_ok_proof.thm_6_stack_ok_proof.
Qed.
Print Assumptions thm_6_stack_ok.

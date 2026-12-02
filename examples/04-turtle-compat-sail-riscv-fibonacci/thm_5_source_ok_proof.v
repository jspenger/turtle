(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import Stdlib.Lists.List.

Require Import turtle.compat.sail.riscv.examples.fib.impl.
Require Import turtle.compat.sail.riscv.examples.fib.thm_5_source_ok_def.

(* The checks of tl_fib: a closed computation. *)
Lemma tl_fib_source_ok :
        _source_ok tl_fib_impl_s = true.
Proof.
        vm_compute. reflexivity.
Qed.

Theorem thm_5_source_ok_proof :
        thm_5_source_ok_def.
Proof.
        unfold thm_5_source_ok_def.
        apply Forall_cons; [exact tl_fib_source_ok |].
        apply Forall_nil.
Qed.

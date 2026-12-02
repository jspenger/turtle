(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.lib.unsafe.libc.prelude_all.
Require Import turtle.compat.sail.riscv.examples.fib.impl.
Require Import turtle.compat.sail.riscv.examples.fib.main.
Require Import turtle.compat.sail.riscv.examples.fib.thm_1_def.
Require turtle.compat.sail.riscv.examples.fib.thm_1_proof.
Require turtle.compat.sail.riscv.examples.fib.thm_2_proof.
Require Import turtle.compat.sail.riscv.examples.fib.thm_3_def.

Theorem thm_3_proof :
        thm_3_def.
Proof.
        unfold thm_3_def.
        intros tau (sigma & Hs & HE & Himpl & Hlibc & Hmain).
        (* thm_1_proof: a behaviour of the spec with the same image *)
        assert (H1 : (\map (rm e_static) (E e_static \land exec_static tl_fib_impl_s))%tla tau).
        { exists sigma. split; [exact Hs |]. exact (conj HE Himpl). }
        destruct (turtle.compat.sail.riscv.examples.fib.thm_1_proof.thm_1_proof tau H1)
                as (sigma' & Hs' & Hspec).
        exists sigma'. split; [exact Hs' |].
        split; [exact Hspec |]. split.
        - (* thm_2_1_proof: the libc holds of it *)
          assert (H2 : (\map (rm e_static) (E e_static \land unsafe_libc e_static))%tla tau).
          { exists sigma. split; [exact Hs |]. exact (conj HE Hlibc). }
          exact (turtle.compat.sail.riscv.examples.fib.thm_2_proof.thm_2_1_proof tau H2 sigma' Hs').
        - (* thm_2_2_proof: main holds of it *)
          assert (H2 : (\map (rm e_static) (E e_static \land exec_static main_s))%tla tau).
          { exists sigma. split; [exact Hs |]. exact (conj HE Hmain). }
          exact (turtle.compat.sail.riscv.examples.fib.thm_2_proof.thm_2_2_proof tau H2 sigma' Hs').
Qed.

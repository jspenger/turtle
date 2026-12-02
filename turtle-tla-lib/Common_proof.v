(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import PeanoNat Lia.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.Common_def.

Lemma stuttering_equivalent0_pointwise {State1 State2 : Type} (R : State1 -> State2 -> Prop) (b : behavior State1) (c : behavior State2) :
    (forall n : nat, R (b n) (c n)) ->
        util_stuttering_equivalent_rel R b c.
Proof.
    intros H. exists (fun n => n), (fun n => n). repeat split.
    - intros n. exact (Nat.le_succ_diag_r n).
    - intros n. exact (Nat.le_succ_diag_r n).
    - intros y. exists y. reflexivity.
    - intros y. exists y. reflexivity.
    - exact H.
Qed.

Lemma stuttering_equivalent_pointwise {State : Type} (b c : behavior State) :
    (forall n : nat, b n = c n) ->
        util_stuttering_equivalent b c.
Proof.
    intros H. exact (stuttering_equivalent0_pointwise eq b c H).
Qed.

Lemma util_suffix_0_proof {State : Type} (beh : behavior State) :
    @util_suffix_0_def State beh.
Proof.
    unfold util_suffix_0_def.
    reflexivity.
Qed.

Lemma util_beh_eq_proof {State : Type} (b c : behavior State) :
    @util_beh_eq_def State b c.
Proof.
    unfold util_beh_eq_def.
    exact (stuttering_equivalent_pointwise b c).
Qed.


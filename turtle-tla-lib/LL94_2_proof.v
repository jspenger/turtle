(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import PeanoNat Lia.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.LL94_2_def.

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

Lemma stuttering_equivalent0_sym {State : Type} (R : State -> State -> Prop) (b c : behavior State) :
    (forall s t : State, R s t -> R t s) ->
        util_stuttering_equivalent_rel R b c ->
            util_stuttering_equivalent_rel R c b.
Proof.
    intros HR [f [g [Hf [Hg [Sf [Sg H]]]]]]. exists g, f. repeat split.
    - exact Hg.
    - exact Hf.
    - exact Sg.
    - exact Sf.
    - intros n. exact (HR _ _ (H n)).
Qed.

Lemma equal_up_to_x_refl_proof {Id Var : Type} (x : Id) (s : LL94_2_def.State Id Var) :
    @equal_up_to_x_refl_def Id Var x s.
Proof. intros y _. reflexivity. Qed.

Lemma EE1_proof {Id Var : Type} (x : Id) (F : property (LL94_2_def.State Id Var)) :
    @EE1_def Id Var x F.
Proof.
    unfold EE1_def.
    intros beh HF. exists beh.
    split; [| exact HF].
    apply stuttering_equivalent0_pointwise. intros n. apply equal_up_to_x_refl_proof.
Qed.

Lemma EE2_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE2_def Id Var x F G.
Proof.
    unfold EE2_def.
    intros Hfree HFG beh [beh1 [Hse HF]].
    apply Hfree. exists beh1. split; [exact Hse | exact (HFG beh1 HF)].
Qed.

Lemma EE3_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE3_def Id Var x F G.
Proof.
    unfold EE3_def.
    intros HFG beh [beh1 [Hse HF]].
    exists beh1. split; [exact Hse | exact (HFG beh1 HF)].
Qed.

Lemma EE4_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE4_def Id Var x F G.
Proof.
    unfold EE4_def.
    intros Hfree beh. split.
    - intros [beh1 [Hse [HF HG]]]. split.
        + apply Hfree. exists beh1. split; [exact Hse | exact HF].
        + exists beh1. split; [exact Hse | exact HG].
    - intros [HF [beh1 [Hse HG]]]. exists beh1. split; [exact Hse |].
        split; [| exact HG]. apply Hfree. exists beh.
        split; [| exact HF].
        apply stuttering_equivalent0_sym; [| exact Hse].
        intros s t Hst y Hy. exact (eq_sym (Hst y Hy)).
Qed.

Lemma FF1_proof {Id Var : Type} (x : Id) (F : property (LL94_2_def.State Id Var)) :
    @FF1_def Id Var x F.
Proof.
    unfold FF1_def.
    intros beh HA. apply (HA beh).
    apply stuttering_equivalent0_pointwise. intros n. apply equal_up_to_x_refl_proof.
Qed.

Lemma FF2_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF2_def Id Var x F G.
Proof.
    unfold FF2_def.
    intros Hfree HGF beh HG beh1 Hse. exact (HGF beh1 (Hfree beh HG beh1 Hse)).
Qed.

Lemma FF3_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF3_def Id Var x F G.
Proof.
    unfold FF3_def.
    intros HFG beh HA beh1 Hse. exact (HFG beh1 (HA beh1 Hse)).
Qed.

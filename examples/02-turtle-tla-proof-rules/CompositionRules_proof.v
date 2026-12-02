(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import turtle.tla.TLA_2.
Require Import turtle.gen.c_proof.
Require Import turtle.examples.proofrules.CompositionRules_def.

Lemma property_implies_closure_proof {State : Type} (F : property State) :
    @property_implies_closure_def State F.
Proof.
    unfold property_implies_closure_def.
    exact (c_proof.property_implies_closure F).
Qed.

Lemma machine_closed_def_iff_proof {State : Type} (F L : property State) :
    @machine_closed_def_iff_def State F L.
Proof.
    unfold machine_closed_def_iff_def.
    split.
    - intros Hmc.
        assert (Hmono : forall (beh : behavior State) (n : nat),
                    util_tts F beh n -> util_tts (F \land L)%tla beh n).
        { intros beh n. apply (util_tts_mono F (F \land L)%tla beh n).
            intros c HF. exact (proj2 (Hmc c) HF). }
        split; [| exact Hmono].
        intros beh HC. apply (proj1 (Hmc beh)).
        intros n. exact (Hmono beh n (HC n)).
    - intros [Hsafe Hcompl] beh. split.
        + intros HC. apply (Hsafe beh). intros n.
            exact (util_tts_mono (F \land L)%tla F beh n
                       (fun c HFL => property_implies_closure_proof F c (proj1 HFL))
                       (HC n)).
        + intros HF n.
            exact (Hcompl beh n (property_implies_closure_proof F beh HF n)).
Qed.

Theorem Decomposition0_proof {State : Type} (E Ml M : nat -> property State) :
    @Decomposition0_def State E Ml M.
Proof.
    unfold Decomposition0_def.
    intros Hyp1 Hyp2 beh HMl i.
    induction (Nat.lt_wf_0 i) as [i _ IH].
    exact (Hyp2 i beh (conj (Hyp1 i beh IH) (conj (HMl i) IH))).
Qed.

Example ex_01_proof {State : Type} (Ml0 M0 Ml1 M1 : property State) :
    @CompositionRules_def.ex_01_def State Ml0 M0 Ml1 M1.
Proof.
    unfold CompositionRules_def.ex_01_def.
    intros H0 H1 beh [HMl0 HMl1].
    assert (HM0 : M0 beh) by exact (H0 beh HMl0).
    split; [exact HM0 | exact (H1 beh (conj HM0 HMl1))].
Qed.

Corollary Decomposition1_proof {State : Type} (dep : nat -> nat -> Prop) (E Ml M : nat -> property State) :
    @Decomposition1_def State dep E Ml M.
Proof.
    unfold Decomposition1_def.
    intros Hwf Hyp1 Hyp2 beh HMl i.
    induction (Hwf i) as [i _ IH].
    exact (Hyp2 i beh (conj (Hyp1 i beh IH) (conj (HMl i) IH))).
Qed.

Corollary Decomposition2_proof {State : Type} {State2 : Type} (r : State -> State2 -> Prop) (E : nat -> property State2) (Ml : nat -> property State) (M : nat -> property State2) :
    @Decomposition2_def State State2 r E Ml M.
Proof.
    unfold Decomposition2_def.
    intros Hyp1 Hyp2 beh [c [Hsc HMl]] i.
    induction (Nat.lt_wf_0 i) as [i _ IH].
    apply (Hyp2 i beh). split; [exact (Hyp1 i beh IH) |].
    split; [exists c; split; [exact Hsc | exact (HMl i)] | exact IH].
Qed.

Theorem Composition0_proof {State : Type} (E M : property State) (E_ M_ : nat -> property State) :
    @Composition0_def State E M E_ M_.
Proof.
    unfold Composition0_def.
    intros Hyp1 Hyp2 beh Hspec HE.
    apply (Hyp2 beh). split; [exact HE |].
    intros i. induction (Nat.lt_wf_0 i) as [i _ IH].
    exact (Hspec i (Hyp1 beh i (conj HE IH))).
Qed.

Theorem GeneralDecomposition0_proof {State : Type} (E : property State) (E_ Ml_ M_ : nat -> property State) :
    @GeneralDecomposition0_def State E E_ Ml_ M_.
Proof.
    unfold GeneralDecomposition0_def.
    intros Hyp1 Hyp2b beh [HE HMl] i.
    induction (Nat.lt_wf_0 i) as [i _ IH].
    exact (Hyp2b i beh (conj (Hyp1 i beh (conj HE IH)) (conj (HMl i) IH))).
Qed.

Corollary GeneralDecomposition1_proof {State : Type} (dep : nat -> nat -> Prop) (E : property State) (E_ Ml_ M_ : nat -> property State) :
    @GeneralDecomposition1_def State dep E E_ Ml_ M_.
Proof.
    unfold GeneralDecomposition1_def.
    intros Hwf Hyp1 Hyp2b beh [HE HMl] i.
    induction (Hwf i) as [i _ IH].
    exact (Hyp2b i beh (conj (Hyp1 i beh (conj HE IH)) (conj (HMl i) IH))).
Qed.

Theorem LocalDecomposition_proof {State : Type} {State2 : Type} (f : State -> State2) (E1 : property State) (E2 : property State2) (F G H : property State) :
    @LocalDecomposition_def State State2 f E1 E2 F G H.
Proof.
    unfold LocalDecomposition_def.
    intros HFG HH HE1 HE2 beh2 (beh1 & Hs & HF & HH1).
    assert (Hw : (\map f H)%tla beh2) by (exists beh1; split; assumption).
    destruct (HFG beh2 (conj (HE2 beh2 Hw) (ex_intro _ beh1 (conj Hs (conj HF (HE1 beh1 HH1)))))) as (beh1' & Hs' & HG).
    exists beh1'. split; [exact Hs' |]. split; [exact HG |].
    exact (HH beh2 (conj (HE2 beh2 Hw) Hw) beh1' Hs').
Qed.

Theorem LocalDecomposition0_proof {State : Type} {State2 : Type} (r : State -> State2 -> Prop) (E1 : property State) (E2 : property State2) (F G H : property State) :
    @LocalDecomposition0_def State State2 r E1 E2 F G H.
Proof.
    unfold LocalDecomposition0_def.
    intros HFG HH HE1 HE2 beh2 (beh1 & Hs & HF & HH1).
    assert (Hw : (\rel_map r H)%tla beh2) by (exists beh1; split; assumption).
    destruct (HFG beh2 (conj (HE2 beh2 Hw) (ex_intro _ beh1 (conj Hs (conj HF (HE1 beh1 HH1)))))) as (beh1' & Hs' & HG).
    exists beh1'. split; [exact Hs' |]. split; [exact HG |].
    exact (HH beh2 (conj (HE2 beh2 Hw) Hw) beh1' Hs').
Qed.

Example ex_02_proof {State : Type} {State2 : Type} (f : State -> State2) (F G H : property State) :
    @CompositionRules_def.ex_02_def State State2 f F G H.
Proof.
    unfold CompositionRules_def.ex_02_def.
    intros HFG HH. apply (LocalDecomposition_proof f (\lift0 True)%tla (\lift0 True)%tla F G H).
    - intros beh2 [_ (beh1 & Hs & HF & _)]. apply HFG. exists beh1. split; assumption.
    - intros beh2 [_ Hw]. exact (HH beh2 Hw).
    - intros beh1 _. exact I.
    - intros beh2 _. exact I.
Qed.


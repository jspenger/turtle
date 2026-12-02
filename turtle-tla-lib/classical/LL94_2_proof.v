(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import Stdlib.Logic.Classical.
Require Import PeanoNat Lia.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.classical.LL94_2_def.

Lemma util_suffix_shift {State : Type} (beh : behavior State) (n m : nat) :
    util_suffix (util_suffix beh n) m = util_suffix beh (n + m).
Proof.
    revert beh. induction n as [| n IH]; intros beh.
    - reflexivity.
    - exact (IH (util_suffix beh 1)).
Qed.

Lemma always_now {State : Type} (F : property State) (beh : behavior State) :
    Always F beh -> F beh.
Proof.
    intros H. exact (H 0).
Qed.

Lemma always_suffix {State : Type} (F : property State) (beh : behavior State) (k : nat) :
    Always F beh -> Always F (util_suffix beh k).
Proof.
    intros H j. rewrite util_suffix_shift. exact (H (k + j)).
Qed.

Lemma prime_suffix {State : Type} (F : property State) (beh : behavior State) (k : nat) :
    Prime F (util_suffix beh k) = F (util_suffix beh (S k)).
Proof.
    unfold Prime. rewrite util_suffix_shift, Nat.add_1_r. reflexivity.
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

Lemma always_p {State V : Type} (P Q N : property State) (f : State -> V)
    (beh : behavior State) :
    valid (P \land [N]_f \impl (P ' \lor Q '))%tla
    -> Always (Stutter N f) beh
    -> Always (Not Q) beh
    -> P beh
    -> Always P beh.
Proof.
    intros Hp1 HN HnoQ HPk m. induction m as [| m IH].
    - exact HPk.
    - destruct (Hp1 (util_suffix beh m) (conj IH (HN m))) as [HP' | HQ'].
        + rewrite prime_suffix in HP'. exact HP'.
        + rewrite prime_suffix in HQ'. destruct (HnoQ _ HQ').
Qed.

Lemma q_of_step {State V : Type} (P Q N A : property State) (f : State -> V)
    (beh : behavior State) (m : nat) :
    valid (P \land <<(N \land A)>>_f \impl Q ')%tla
    -> Always (Stutter N f) beh
    -> Always P beh
    -> NonStutter A f (util_suffix beh m)
    -> Q (util_suffix beh (S m)).
Proof.
    intros Hp2 HN HP [HA Hch].
    destruct (HN m) as [HNm | Hunch]; [| destruct (Hch Hunch)].
    pose proof (Hp2 (util_suffix beh m) (conj (HP m) (conj (conj HNm HA) Hch)))
        as HQ.
    rewrite prime_suffix in HQ. exact HQ.
Qed.

Lemma stutter_of_no_m {State Vf Vg : Type} (N M B : property State) (f : State -> Vf)
    (g : State -> Vg) (beh : behavior State) :
    valid (<<(N \land B)>>_f \impl <<M>>_g)%tla
    -> Always (Stutter N f) beh
    -> Always (Not (NonStutter M g)) beh
    -> Always (Stutter (And N (Not B)) f) beh.
Proof.
    intros Hp1 HN HnoM j. apply NNPP. intro Hns. apply Hns.
    destruct (HN j) as [HNj | Hunch]; [left | right; exact Hunch].
    split; [exact HNj |]. intro HB. apply (HnoM j).
    apply (Hp1 (util_suffix beh j)).
    split; [exact (conj HNj HB) |]. intro Hu. apply Hns. right. exact Hu.
Qed.

Lemma WF1_proof {State : Type} {V : Type} (P Q N A : property State) (f : State -> V) :
    @WF1_def State V P Q N A f.
Proof.
    unfold WF1_def.
    intros [Hp1 [Hp2 Hp3]] beh [HN HWF] k.
    apply (always_suffix _ _ k) in HN, HWF.
    set (b := util_suffix beh k) in *. intro HPk.
    apply NNPP. intro Hno.
    assert (HnoQ : Always (Not Q) b).
    { intros m HQ. apply Hno. exists m. exact HQ. }
    pose proof (always_p _ _ _ _ _ Hp1 HN HnoQ HPk) as HP.
    assert (HEn : Always (Enabled (NonStutter A f)) b).
    { intro j. exact (Hp3 (util_suffix b j) (HP j)). }
    destruct (always_now _ _ HWF HEn) as [m HA].
    exact (HnoQ _ (q_of_step _ _ _ _ _ _ _ Hp2 HN HP HA)).
Qed.

Lemma WF2_proof {State : Type} {Vf Vg : Type} (N M A B P F : property State) (f : State -> Vf) (g : State -> Vg) :
    @WF2_def State Vf Vg N M A B P F f g.
Proof.
    unfold WF2_def.
    intros [Hp1 [Hp2 [Hp3 Hp4]]] beh [HN [HWF HF]] k.
    apply (always_suffix _ _ k) in HN, HWF, HF.
    set (b := util_suffix beh k) in *. intro HEnM.
    apply NNPP. intro Hno.
    assert (HnoM : Always (Not (NonStutter M g)) b).
    { intros m HM. apply Hno. exists m. exact HM. }
    pose proof (stutter_of_no_m _ _ _ _ _ _ Hp1 HN HnoM) as HNB.
    assert (HEnMk : Eventually (Always (Enabled (NonStutter M g))) b).
    { exists 0. exact HEnM. }
    destruct (Hp4 b (conj HNB (conj HWF (conj HF HEnMk)))) as [d HPd].
    apply (always_suffix _ _ d) in HN, HWF, HEnM, HnoM.
    set (c := util_suffix b d) in *.
    assert (HEnA : Always (Enabled (NonStutter A f)) c).
    { intro j. exact (Hp3 (util_suffix c j) (conj (HPd j) (HEnM j))). }
    destruct (always_now _ _ HWF HEnA) as [m [HA Hch]].
    destruct (HN m) as [HNm | Hunch]; [| destruct (Hch Hunch)].
    apply (HnoM m). apply (Hp1 (util_suffix c m)).
    split; [split; [exact HNm |] | exact Hch].
    apply (Hp2 (util_suffix c m)). split; [exact (HPd m) |].
    split; [rewrite prime_suffix; exact (HPd (S m)) |].
    exact (conj (conj (conj HNm HA) Hch) (HEnM m)).
Qed.

Lemma SF1_proof {State : Type} {V : Type} (P Q N A F : property State) (f : State -> V) :
    @SF1_def State V P Q N A F f.
Proof.
    unfold SF1_def.
    intros [Hp1 [Hp2 Hp3]] beh [HN [HSF HF]] k.
    apply (always_suffix _ _ k) in HN, HSF, HF.
    set (b := util_suffix beh k) in *. intro HPk.
    apply NNPP. intro Hno.
    assert (HnoQ : Always (Not Q) b).
    { intros m HQ. apply Hno. exists m. exact HQ. }
    pose proof (always_p _ _ _ _ _ Hp1 HN HnoQ HPk) as HP.
    assert (HEn : Always (Eventually (Enabled (NonStutter A f))) b).
    { intro j. apply (Hp3 (util_suffix b j)).
        split; [exact (always_suffix _ _ j HP) |].
        split; [exact (always_suffix _ _ j HN) |].
        exact (always_suffix _ _ j HF). }
    destruct (always_now _ _ HSF HEn) as [m HA].
    exact (HnoQ _ (q_of_step _ _ _ _ _ _ _ Hp2 HN HP HA)).
Qed.

Lemma SF2_proof {State : Type} {Vf Vg : Type} (N M A B P F : property State) (f : State -> Vf) (g : State -> Vg) :
    @SF2_def State Vf Vg N M A B P F f g.
Proof.
    unfold SF2_def.
    intros [Hp1 [Hp2 [Hp3 Hp4]]] beh [HN [HSF HF]] k.
    apply (always_suffix _ _ k) in HN, HSF, HF.
    set (b := util_suffix beh k) in *. intro HEnM.
    apply NNPP. intro Hno.
    assert (HnoM : Always (Not (NonStutter M g)) b).
    { intros m HM. apply Hno. exists m. exact HM. }
    pose proof (stutter_of_no_m _ _ _ _ _ _ Hp1 HN HnoM) as HNB.
    destruct (Hp4 b (conj HNB (conj HSF (conj HF HEnM)))) as [d HPd].
    apply (always_suffix _ _ d) in HN, HSF, HEnM, HnoM.
    set (c := util_suffix b d) in *.
    assert (HEnA : Always (Eventually (Enabled (NonStutter A f))) c).
    { intro j. destruct (HEnM j) as [i HEi]. exists i.
        apply (Hp3 (util_suffix (util_suffix c j) i)).
        split; [exact (always_suffix _ _ j HPd i) | exact HEi]. }
    destruct (always_now _ _ HSF HEnA) as [m [HA Hch]].
    destruct (HN m) as [HNm | Hunch]; [| destruct (Hch Hunch)].
    apply (HnoM m). apply (Hp1 (util_suffix c m)).
    split; [split; [exact HNm |] | exact Hch].
    apply (Hp2 (util_suffix c m)). split; [exact (HPd m) |].
    split; [rewrite prime_suffix; exact (HPd (S m)) |].
    exact (conj (conj HNm HA) Hch).
Qed.

Lemma FF4_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF4_def Id Var x F G.
Proof.
    unfold FF4_def.
    intros Hfree beh. split.
    - intros HA. apply NNPP. intros Hn. apply Hn. right. intros beh1 Hse.
        destruct (HA beh1 Hse) as [HF | HG].
        + exfalso. apply Hn. left. apply (Hfree beh1 HF).
            apply stuttering_equivalent0_sym; [| exact Hse].
            intros s t Hst y Hy. exact (eq_sym (Hst y Hy)).
        + exact HG.
    - intros [HF | HG] beh1 Hse.
        + left. exact (Hfree beh HF beh1 Hse).
        + right. exact (HG beh1 Hse).
Qed.

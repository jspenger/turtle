(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import turtle.tla.TLA_2.
Require Import PeanoNat Lia.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.AL95_def.

Lemma stuttering_equivalent_expand {State : Type} (b c : behavior State) (f : nat -> nat) :
    util_monotone f -> util_surjective f ->
        (forall n : nat, b (f n) = c n) ->
            util_stuttering_equivalent b c.
Proof.
    intros Hf Sf H. exists f, (fun n => n). repeat split.
    - exact Hf.
    - intros n. exact (Nat.le_succ_diag_r n).
    - exact Sf.
    - intros y. exists y. reflexivity.
    - exact H.
Qed.

Definition util_stutter_at {State : Type} (beh : behavior State) (m k : nat) : behavior State :=
    fun i =>
        if Nat.leb i m then beh i
        else if Nat.leb i (m + k) then beh m
        else beh (i - k).

#[local] Definition util_stutter_map (m k i : nat) : nat :=
    if Nat.leb i m then i else if Nat.leb i (m + k) then m else i - k.

#[local] Lemma util_stutter_map_monotone (m k : nat) :
    util_monotone (util_stutter_map m k).
Proof.
    intros i. unfold util_stutter_map.
    destruct (Nat.leb_spec i m); destruct (Nat.leb_spec (S i) m);
        destruct (Nat.leb_spec i (m + k)); destruct (Nat.leb_spec (S i) (m + k)); lia.
Qed.

#[local] Lemma util_stutter_map_surjective (m k : nat) :
    util_surjective (util_stutter_map m k).
Proof.
    intros y. unfold util_stutter_map.
    destruct (Nat.leb_spec y m) as [Hy | Hy].
    - exists y. destruct (Nat.leb_spec y m); [reflexivity | lia].
    - exists (y + k).
      destruct (Nat.leb_spec (y + k) m); [lia |].
      destruct (Nat.leb_spec (y + k) (m + k)); lia.
Qed.

Lemma stuttering_equivalent_stutter_at {State : Type} (beh : behavior State) (m k : nat) :
    util_stuttering_equivalent beh (util_stutter_at beh m k).
Proof.
    apply (stuttering_equivalent_expand beh (util_stutter_at beh m k) (util_stutter_map m k)).
    - exact (util_stutter_map_monotone m k).
    - exact (util_stutter_map_surjective m k).
    - intros n. unfold util_stutter_at, util_stutter_map.
      destruct (Nat.leb n m); destruct (Nat.leb n (m + k)); reflexivity.
Qed.

Lemma property_implies_closure {State : Type} (F : property State) :
    valid (F \impl util_closure F)%tla.
Proof.
    intros beh HF n. right. exists beh.
    split; [exact HF | intros i _; reflexivity].
Qed.

Lemma util_tts_agree {State : Type} (P : property State)
        (beh c : behavior State) (n : nat) :
    (forall i : nat, i < n -> beh i = c i) ->
        util_tts P beh n -> util_tts P c n.
Proof.
    intros Hbc [Hn | [d [HP Hag]]]; [left; exact Hn |].
    right. exists d. split; [exact HP |].
    intros i Hi. rewrite (Hag i Hi). exact (Hbc i Hi).
Qed.

Lemma util_tts_mono {State : Type} (P Q : property State)
        (beh : behavior State) (n : nat) :
    (forall c : behavior State, P c -> util_closure Q c) ->
        util_tts P beh n -> util_tts Q beh n.
Proof.
    intros HPQ [Hn | [c [HP Hag]]]; [left; exact Hn |].
    exact (util_tts_agree Q c beh n Hag (HPQ c HP n)).
Qed.

Lemma util_tts_closure {State : Type} (F : property State)
        (beh : behavior State) (n : nat) :
    util_tts (util_closure F) beh n <-> util_tts F beh n.
Proof.
    split.
    - apply (util_tts_mono (util_closure F) F beh n). intros c HC. exact HC.
    - apply (util_tts_mono F (util_closure F) beh n). intros c HF.
        exact (property_implies_closure (util_closure F) c
                   (property_implies_closure F c HF)).
Qed.

Lemma util_tts_downward {State : Type} (F : property State)
        (beh : behavior State) (m n : nat) :
    m <= n -> util_tts F beh n -> util_tts F beh m.
Proof.
    intros Hmn [Hn | [c [HF Hag]]]; [left; lia | right].
    exists c. split; [exact HF | intros i Hi; apply Hag; lia].
Qed.

Definition util_trunc {State : Type} (beh : behavior State)
        (m : nat) : behavior State :=
    fun i => beh (Nat.min i m).

Lemma util_trunc_agree {State : Type} (beh : behavior State)
        (m i : nat) :
    i < S m -> util_trunc beh m i = beh i.
Proof.
    intros Hi. unfold util_trunc. rewrite (Nat.min_l i m); [reflexivity | lia].
Qed.

Lemma util_trunc_plus {State V : Type} (F : property State)
        (v : State -> V) (beh : behavior State) (m : nat) :
    util_tts F beh m ->
        util_plus_operator (util_closure F) v (util_trunc beh m).
Proof.
    intros HF. right. exists m. split.
    - intros k Hk. unfold util_trunc.
        rewrite (Nat.min_r k m Hk), (Nat.min_r (S k) m) by lia. reflexivity.
    - apply (proj2 (util_tts_closure F (util_trunc beh m) m)).
        apply (util_tts_agree F beh (util_trunc beh m) m); [| exact HF].
        intros i Hi. symmetry. apply util_trunc_agree. lia.
Qed.

Lemma util_tts_freeze {State : Type} (F : property State)
        (beh : behavior State) (m : nat) :
    util_stuttering_closed F ->
        util_tts F beh (S m) -> util_closure F (util_trunc beh m).
Proof.
    intros Hsc [Habs | [d [HF Hag]]]; [discriminate Habs |].
    intros p. right. exists (util_stutter_at d m p). split.
    - exact (Hsc d _ (stuttering_equivalent_stutter_at d m p) HF).
    - intros i Hi. unfold util_stutter_at, util_trunc.
        destruct (Nat.leb_spec i m) as [Him | Him].
        + rewrite (Nat.min_l i m Him). exact (Hag i (le_n_S i m Him)).
        + rewrite (Nat.min_r i m (Nat.lt_le_incl m i Him)).
            destruct (Nat.leb_spec i (m + p)); [| lia].
            exact (Hag m (Nat.lt_succ_diag_r m)).
Qed.

Lemma util_prefix_induction {State : Type} (E : property State)
        (E_ M_ : nat -> property State) (b : behavior State) :
    util_stuttering_closed E ->
    (forall (i : nat) (c : behavior State),
        util_closure E c /\ (forall j : nat, util_closure (M_ j) c) ->
            E_ i c) ->
    (forall m k : nat,
        util_tts (E_ k) b m -> util_closure (M_ k) (util_trunc b m)) ->
    forall m : nat, util_tts E b m -> forall j : nat, util_tts (E_ j) b m.
Proof.
    intros HscE Hyp1 Hstep m.
    induction m as [| m IH]; intros HEm j; [left; reflexivity |].
    right. exists (util_trunc b m). split.
    - apply (Hyp1 j (util_trunc b m)).
        split; [exact (util_tts_freeze E b m HscE HEm) |].
        intros k. apply (Hstep m k).
        exact (IH (util_tts_downward E b m (S m) (Nat.le_succ_diag_r m) HEm) k).
    - intros i Hi. apply util_trunc_agree. exact Hi.
Qed.

Theorem Decomposition_proof {State : Type} {V : Type} (v : State -> V) (E Ml M : nat -> property State) :
    @Decomposition_def State V v E Ml M.
Proof.
    unfold Decomposition_def.
    intros Hstut Hyp1 Hyp2a Hyp2b beh HMl.
    assert (HCMl : forall j : nat, util_closure (Ml j) beh)
        by (intros j; exact (property_implies_closure (Ml j) beh (HMl j))).
    assert (HE : forall n i : nat, util_tts (E i) beh n).
    { intros n i.
        refine (util_prefix_induction (\lift0 True)%tla E M beh _ _ _ n
                    (property_implies_closure (\lift0 True)%tla beh I n) i).
        - intros b c _ Hb. exact Hb.
        - intros k b [_ HC]. exact (Hyp1 k b HC).
        - intros m k HEk. apply (Hyp2a k (util_trunc beh m)).
            split; [exact (util_trunc_plus (E k) v beh m HEk) |].
            exact (util_tts_freeze (Ml k) beh m (Hstut k) (HCMl k (S m))). }
    assert (HC : forall j : nat, util_closure (M j) beh).
    { intros j. apply (Hyp2a j beh). split; [| exact (HCMl j)].
        left. intros n. exact (HE n j). }
    intros i. induction (Nat.lt_wf_0 i) as [i _ IH].
    exact (Hyp2b i beh (conj (Hyp1 i beh HC) (conj (HMl i) IH))).
Qed.

Theorem Composition_proof {State : Type} {V : Type} (v : State -> V) (E M : property State) (E_ M_ : nat -> property State) :
    @Composition_def State V v E M E_ M_.
Proof.
    unfold Composition_def.
    intros HscE HscM Hyp1 Hyp2a Hyp2b beh Hspec.
    assert (HQ : forall m : nat,
                util_tts E beh m -> forall j : nat, util_tts (E_ j) beh m).
    { apply (util_prefix_induction E E_ M_ beh HscE (fun i c => Hyp1 c i)).
        intros m k HEk.
        exact (util_tts_freeze (M_ k) beh m (HscM k) (proj2 (Hspec k) m HEk)). }
    split.
    - intros HE.
        assert (HCE : util_closure E beh)
            by exact (property_implies_closure E beh HE).
        assert (HCall : forall j : nat, util_closure (M_ j) beh).
        { intros j p. destruct p as [| p]; [left; reflexivity |].
            exact (proj2 (Hspec j) p (HQ p (HCE p) j)). }
        apply (Hyp2b beh). split; [exact HE |].
        intros j. exact (proj1 (Hspec j) (Hyp1 beh j (conj HCE HCall))).
    - intros n HEn.
        assert (HCM : util_closure M (util_trunc beh n)).
        { apply (Hyp2a (util_trunc beh n)).
            split; [exact (util_trunc_plus E v beh n HEn) |].
            intros k. apply (util_tts_freeze (M_ k) beh n (HscM k)).
            exact (proj2 (Hspec k) n (HQ n HEn k)). }
        apply (util_tts_agree M (util_trunc beh n) beh (S n));
            [| exact (HCM (S n))].
        intros i Hi. apply util_trunc_agree. exact Hi.
Qed.

Corollary CompositionCor1_proof {State : Type} {V : Type} (v : State -> V) (E Ml M : property State) :
    @CompositionCor1_def State V v E Ml M.
Proof.
    unfold CompositionCor1_def.
    intros HscE HscMl Hsafe Hyp_a Hyp_b beh Hspec.
    pose (E_ := (fun j : nat => match j with 0 => E | _ => \lift0 True end)%tla).
    pose (M_ := (fun j : nat => match j with 0 => Ml | _ => \lift0 True end)%tla).
    refine (Composition_proof v E M E_ M_ HscE _ _ _ _ beh _).
    - intros [| j]; [exact HscMl | intros b c _ Hb; exact Hb].
    - intros b [| j] [HCE HCall]; [exact (Hsafe b HCE) | exact I].
    - intros b [Hplus HCall]. apply (Hyp_a b). split; [| exact (HCall 0)].
        destruct Hplus as [HCE | [k [Hfrz HEk]]].
        + left. exact (Hsafe b HCE).
        + right. exists k.
            split; [exact Hfrz | exact (proj1 (util_tts_closure E b k) HEk)].
    - intros b [HE Hall]. exact (Hyp_b b (conj HE (Hall 0))).
    - intros [| j]; [exact Hspec |].
        split; [intros _; exact I |].
        intros n _. right. exists beh.
        split; [exact I | intros i _; reflexivity].
Qed.

Theorem GeneralDecomposition_proof {State : Type} {V : Type} (v : State -> V) (E : property State) (E_ Ml_ M_ : nat -> property State) :
    @GeneralDecomposition_def State V v E E_ Ml_ M_.
Proof.
    unfold GeneralDecomposition_def.
    intros HscE HscMl Hyp1 Hyp2a Hyp2b.
    assert (HQ : forall b : behavior State,
                (forall j : nat, util_closure (Ml_ j) b) ->
                    forall m : nat, util_tts E b m ->
                        forall j : nat, util_tts (E_ j) b m).
    { intros b HMl. apply (util_prefix_induction E E_ M_ b HscE Hyp1).
        intros m k HEk. apply (Hyp2a k (util_trunc b m)).
        split; [exact (util_trunc_plus (E_ k) v b m HEk) |].
        exact (util_tts_freeze (Ml_ k) b m (HscMl k) (HMl k (S m))). }
    split.
    - intros b [Hplus HMl] j.
        apply (Hyp2a j b). split; [| exact (HMl j)].
        destruct Hplus as [HCE | [k [Hfrz HEk]]].
        + left. intros m. exact (HQ b HMl m (HCE m) j).
        + right. exists k. split; [exact Hfrz |].
            apply (proj2 (util_tts_closure (E_ j) b k)).
            exact (HQ b HMl k (proj1 (util_tts_closure E b k) HEk) j).
    - intros b [HE HMl].
        assert (HCMl : forall j : nat, util_closure (Ml_ j) b)
            by (intros j; exact (property_implies_closure (Ml_ j) b (HMl j))).
        assert (HCE : util_closure E b)
            by exact (property_implies_closure E b HE).
        assert (HCall : forall j : nat, util_closure (M_ j) b).
        { intros j. apply (Hyp2a j b). split; [| exact (HCMl j)].
            left. intros m. exact (HQ b HCMl m (HCE m) j). }
        intros j. induction (Nat.lt_wf_0 j) as [j _ IH].
        exact (Hyp2b j b (conj (Hyp1 j b (conj HCE HCall)) (conj (HMl j) IH))).
Qed.


(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import PeanoNat Lia.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.Map_def.

Lemma util_monotone_le (f : nat -> nat) :
    util_monotone f ->
        forall n m : nat, n <= m -> f n <= f m.
Proof.
    intros Hf n m Hnm. induction Hnm as [| m Hnm IH].
    - apply Nat.le_refl.
    - exact (Nat.le_trans _ _ _ IH (Hf m)).
Qed.

Lemma util_monotone_surjective_0 (f : nat -> nat) :
    util_monotone f -> util_surjective f ->
        f 0 = 0.
Proof.
    intros Hm Hs. destruct (Hs 0) as [x Hx].
    pose proof (util_monotone_le f Hm 0 x (Nat.le_0_l x)). lia.
Qed.

Lemma util_monotone_surjective_step (f : nat -> nat) :
    util_monotone f -> util_surjective f ->
        forall n : nat, f (S n) = f n \/ f (S n) = S (f n).
Proof.
    intros Hm Hs n. destruct (Hs (S (f n))) as [x Hx].
    destruct (Nat.le_gt_cases x n) as [Hxn | Hxn].
    - pose proof (util_monotone_le f Hm x n Hxn). lia.
    - pose proof (util_monotone_le f Hm (S n) x Hxn). pose proof (Hm n). lia.
Qed.

Lemma util_monotone_compose (f g : nat -> nat) :
    util_monotone f -> util_monotone g ->
        util_monotone (fun n : nat => f (g n)).
Proof.
    intros Hf Hg n. exact (util_monotone_le f Hf (g n) (g (S n)) (Hg n)).
Qed.

Lemma util_surjective_compose (f g : nat -> nat) :
    util_surjective f -> util_surjective g ->
        util_surjective (fun n : nat => f (g n)).
Proof.
    intros Hf Hg y. destruct (Hf y) as [x Hx]. destruct (Hg x) as [z Hz].
    exists z. exact (eq_trans (f_equal f Hz) Hx).
Qed.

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

Lemma stuttering_equivalent_refl {State : Type} (b : behavior State) :
    util_stuttering_equivalent b b.
Proof.
    apply stuttering_equivalent_pointwise. intros n. reflexivity.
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

Lemma stuttering_equivalent_sym {State : Type} (b c : behavior State) :
    util_stuttering_equivalent b c ->
        util_stuttering_equivalent c b.
Proof.
    intros H. exact (stuttering_equivalent0_sym eq b c (fun s t E => eq_sym E) H).
Qed.

#[local] Definition util_walk_step (p q : nat -> nat) (nm : nat * nat) : nat * nat :=
    match nm with
    | (n, m) =>
        if Nat.eq_dec (p (S n)) (p n) then (S n, m)
        else if Nat.eq_dec (q (S m)) (q m) then (n, S m)
        else (S n, S m)
    end.

#[local] Fixpoint util_walk (p q : nat -> nat) (i : nat) : nat * nat :=
    match i with
    | 0 => (0, 0)
    | S i => util_walk_step p q (util_walk p q i)
    end.

#[local] Lemma util_walk_step_facts (p q : nat -> nat) (i : nat) :
    fst (util_walk p q i) <= fst (util_walk p q (S i))
    /\ fst (util_walk p q (S i)) <= S (fst (util_walk p q i))
    /\ snd (util_walk p q i) <= snd (util_walk p q (S i))
    /\ snd (util_walk p q (S i)) <= S (snd (util_walk p q i))
    /\ S (fst (util_walk p q i) + snd (util_walk p q i))
        <= fst (util_walk p q (S i)) + snd (util_walk p q (S i)).
Proof.
    simpl. destruct (util_walk p q i) as [n m]. unfold util_walk_step.
    destruct (Nat.eq_dec (p (S n)) (p n)); [simpl; lia |].
    destruct (Nat.eq_dec (q (S m)) (q m)); simpl; lia.
Qed.

#[local] Lemma util_walk_sum (p q : nat -> nat) (i : nat) :
    i <= fst (util_walk p q i) + snd (util_walk p q i).
Proof.
    induction i as [| i IH].
    - exact (Nat.le_0_l _).
    - destruct (util_walk_step_facts p q i) as [_ [_ [_ [_ H]]]]. lia.
Qed.

#[local] Lemma util_walk_inv (p q : nat -> nat) :
    util_monotone p -> util_surjective p -> util_monotone q -> util_surjective q ->
        forall i : nat, p (fst (util_walk p q i)) = q (snd (util_walk p q i)).
Proof.
    intros Hp Sp Hq Sq i. induction i as [| i IH].
    - simpl. rewrite (util_monotone_surjective_0 p Hp Sp).
      rewrite (util_monotone_surjective_0 q Hq Sq). reflexivity.
    - simpl. destruct (util_walk p q i) as [n m]. simpl in IH. unfold util_walk_step.
      destruct (Nat.eq_dec (p (S n)) (p n)) as [E1 | E1]; [simpl; lia |].
      destruct (Nat.eq_dec (q (S m)) (q m)) as [E2 | E2]; [simpl; lia |].
      simpl.
      destruct (util_monotone_surjective_step p Hp Sp n) as [H1 | H1]; [contradiction |].
      destruct (util_monotone_surjective_step q Hq Sq m) as [H2 | H2]; [contradiction |].
      lia.
Qed.

#[local] Lemma util_walk_cofinal (p q a b : nat -> nat) :
    (forall i : nat, i <= a i + b i) ->
    (forall i : nat, p (a i) = q (b i)) ->
    util_monotone p -> util_monotone q -> util_surjective q ->
        forall N : nat, exists i : nat, N <= a i.
Proof.
    intros Hsum Hinv Hp Hq Sq N. destruct (Sq (S (p N))) as [X HX].
    exists (N + X).
    destruct (Nat.le_gt_cases N (a (N + X))) as [H | H]; [exact H |].
    exfalso.
    pose proof (Hsum (N + X)). pose proof (Hinv (N + X)).
    pose proof (util_monotone_le p Hp (a (N + X)) N (Nat.lt_le_incl _ _ H)).
    assert (HX' : X <= b (N + X)) by lia.
    pose proof (util_monotone_le q Hq X (b (N + X)) HX').
    lia.
Qed.

#[local] Lemma util_surjective_of_steps (s : nat -> nat) :
    s 0 = 0 ->
    (forall i : nat, s (S i) <= S (s i)) ->
    (forall N : nat, exists i : nat, N <= s i) ->
        util_surjective s.
Proof.
    intros H0 Hs Hu k. destruct (Hu k) as [i Hi]. revert Hi. revert k.
    induction i as [| i IH]; intros k Hk.
    - exists 0. lia.
    - destruct (Nat.le_gt_cases k (s i)) as [Hle | Hgt].
      + exact (IH k Hle).
      + exists (S i). pose proof (Hs i). lia.
Qed.

#[local] Lemma util_walk_merge (p q : nat -> nat) :
    util_monotone p -> util_surjective p -> util_monotone q -> util_surjective q ->
        exists n m : nat -> nat,
            util_monotone n /\ util_monotone m
            /\ util_surjective n /\ util_surjective m
            /\ (forall i : nat, p (n i) = q (m i)).
Proof.
    intros Hp Sp Hq Sq.
    pose proof (util_walk_inv p q Hp Sp Hq Sq) as Hinv.
    assert (Hsum : forall i : nat, i <= snd (util_walk p q i) + fst (util_walk p q i)).
    { intros i. pose proof (util_walk_sum p q i). lia. }
    assert (Hinv' : forall i : nat, q (snd (util_walk p q i)) = p (fst (util_walk p q i))).
    { intros i. symmetry. exact (Hinv i). }
    exists (fun i => fst (util_walk p q i)), (fun i => snd (util_walk p q i)).
    repeat split.
    - intros i. destruct (util_walk_step_facts p q i) as [H _]. exact H.
    - intros i. destruct (util_walk_step_facts p q i) as [_ [_ [H _]]]. exact H.
    - apply util_surjective_of_steps.
      + reflexivity.
      + intros i. destruct (util_walk_step_facts p q i) as [_ [H _]]. exact H.
      + exact (util_walk_cofinal p q (fun i => fst (util_walk p q i))
            (fun i => snd (util_walk p q i)) (util_walk_sum p q) Hinv Hp Hq Sq).
    - apply util_surjective_of_steps.
      + reflexivity.
      + intros i. destruct (util_walk_step_facts p q i) as [_ [_ [_ [H _]]]]. exact H.
      + exact (util_walk_cofinal q p (fun i => snd (util_walk p q i))
            (fun i => fst (util_walk p q i)) Hsum Hinv' Hq Hp Sp).
    - exact Hinv.
Qed.

Lemma stuttering_equivalent0_compose {State1 State2 State3 : Type} (R1 : State1 -> State2 -> Prop) (R2 : State2 -> State3 -> Prop) (a : behavior State1) (b : behavior State2) (c : behavior State3) :
    util_stuttering_equivalent_rel R1 a b ->
        util_stuttering_equivalent_rel R2 b c ->
            util_stuttering_equivalent_rel (fun x z => exists y, R1 x y /\ R2 y z) a c.
Proof.
    intros [f1 [g1 [Hf1 [Hg1 [Sf1 [Sg1 H1]]]]]] [f2 [g2 [Hf2 [Hg2 [Sf2 [Sg2 H2]]]]]].
    destruct (util_walk_merge g1 f2 Hg1 Sg1 Hf2 Sf2) as [n [m [Hn [Hm [Sn [Sm Hnm]]]]]].
    exists (fun i => f1 (n i)), (fun i => g2 (m i)). repeat split.
    - exact (util_monotone_compose f1 n Hf1 Hn).
    - exact (util_monotone_compose g2 m Hg2 Hm).
    - exact (util_surjective_compose f1 n Sf1 Sn).
    - exact (util_surjective_compose g2 m Sg2 Sm).
    - intros i. exists (b (g1 (n i))). split.
      + exact (H1 (n i)).
      + rewrite (Hnm i). exact (H2 (m i)).
Qed.

Lemma stuttering_equivalent0_mono {State1 State2 : Type} (R R' : State1 -> State2 -> Prop) (b : behavior State1) (c : behavior State2) :
    (forall s t, R s t -> R' s t) ->
        util_stuttering_equivalent_rel R b c ->
            util_stuttering_equivalent_rel R' b c.
Proof.
    intros HR [f [g [Hf [Hg [Sf [Sg H]]]]]]. exists f, g. repeat split.
    - exact Hf.
    - exact Hg.
    - exact Sf.
    - exact Sg.
    - intros n. exact (HR _ _ (H n)).
Qed.

Lemma stuttering_equivalent0_trans {State1 State2 : Type} (R : State1 -> State2 -> Prop) (a : behavior State1) (b c : behavior State2) :
    util_stuttering_equivalent_rel R a b ->
        util_stuttering_equivalent b c ->
            util_stuttering_equivalent_rel R a c.
Proof.
    intros Hab Hbc.
    apply (stuttering_equivalent0_mono (fun s u => exists t, R s t /\ t = u) R).
    - intros s u [t [Ht E]]. rewrite <- E. exact Ht.
    - exact (stuttering_equivalent0_compose R eq a b c Hab Hbc).
Qed.

Lemma stuttering_equivalent_trans {State : Type} (a b c : behavior State) :
    util_stuttering_equivalent a b ->
        util_stuttering_equivalent b c ->
            util_stuttering_equivalent a c.
Proof.
    intros Hab Hbc. exact (stuttering_equivalent0_trans eq a b c Hab Hbc).
Qed.

(* A behavior related step by step to another one along `r`, when `r`
   determines its left state from its right state through `e`. *)
Lemma rel_to_equiv_l {A B : Type} (r : A -> B -> Prop) (e : B -> A) (a : behavior A) (b : behavior B) :
    (forall s1 s2, r s1 s2 -> s1 = e s2) ->
    util_stuttering_equivalent_rel r a b ->
    util_stuttering_equivalent (fun n => e (b n)) a.
Proof.
    intros Hr (f0 & g0 & Hf & Hg & Hsf & Hsg & Hn).
    exists g0, f0. refine (conj Hg (conj Hf (conj Hsg (conj Hsf _)))).
    intros n. symmetry. apply Hr. exact (Hn n).
Qed.

(* The same when `r` determines its right state from its left state through
   `f`. *)
Lemma rel_to_equiv_r {A B : Type} (r : A -> B -> Prop) (f : A -> B) (a : behavior A) (b : behavior B) :
    (forall s1 s2, r s1 s2 -> f s1 = s2) ->
    util_stuttering_equivalent_rel r a b ->
    util_stuttering_equivalent (fun n => f (a n)) b.
Proof.
    intros Hr (f0 & g0 & Hf & Hg & Hsf & Hsg & Hn).
    exists f0, g0. refine (conj Hf (conj Hg (conj Hsf (conj Hsg _)))).
    intros n. apply Hr. exact (Hn n).
Qed.

Theorem map_adj_pre_univ_map_proof {St1 St2 : Type} (f : St1 -> St2) (F : property St1) (G : property St2) :
    @map_adj_pre_univ_map_def St1 St2 f F G.
Proof.
    unfold map_adj_pre_univ_map_def.
    split.
    - intros H beh1 HF beh2 Hse. apply (H beh2). exists beh1. split; assumption.
    - intros H beh2 [beh1 [Hse HF]]. exact (H beh1 HF beh2 Hse).
Qed.

Theorem pre_map_adj_univ_map_proof {St1 St2 : Type} (f : St1 -> St2) (F : property St1) (G : property St2) :
    @pre_map_adj_univ_map_def St1 St2 f F G.
Proof.
    unfold pre_map_adj_univ_map_def.
    split.
    - intros H beh2 HG beh1 Hse. apply (H beh1). exists beh2. split; assumption.
    - intros H beh1 [beh2 [Hse HG]]. exact (H beh2 HG beh1 Hse).
Qed.

Theorem rel_map_adj_pre_univ_rel_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (F : property St1) (G : property St2) :
    @rel_map_adj_pre_univ_rel_map_def St1 St2 r F G.
Proof.
    unfold rel_map_adj_pre_univ_rel_map_def.
    split.
    - intros H beh1 HF beh2 Hse. apply (H beh2). exists beh1. split; assumption.
    - intros H beh2 [beh1 [Hse HF]]. exact (H beh1 HF beh2 Hse).
Qed.

Theorem pre_rel_map_adj_univ_rel_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (F : property St1) (G : property St2) :
    @pre_rel_map_adj_univ_rel_map_def St1 St2 r F G.
Proof.
    unfold pre_rel_map_adj_univ_rel_map_def.
    split.
    - intros H beh2 HG beh1 Hse. apply (H beh1). exists beh2. split; assumption.
    - intros H beh1 [beh2 [Hse HG]]. exact (H beh2 HG beh1 Hse).
Qed.

Theorem subst_equiv_pre_map_proof {St1 St2 : Type} (f : St1 -> St2) (G : property St2) :
    @subst_equiv_pre_map_def St1 St2 f G.
Proof.
    unfold subst_equiv_pre_map_def.
    intros Hc beh1. split.
    - intros HG. exists (fun n => f (beh1 n)). split; [apply stuttering_equivalent_refl | exact HG].
    - intros [beh2 [Hse HG]]. exact (Hc beh2 _ (stuttering_equivalent_sym _ _ Hse) HG).
Qed.

Theorem subst_equiv_pre_univ_map_proof {St1 St2 : Type} (f : St1 -> St2) (G : property St2) :
    @subst_equiv_pre_univ_map_def St1 St2 f G.
Proof.
    unfold subst_equiv_pre_univ_map_def.
    intros Hc beh1. split.
    - intros HG beh2 Hse. exact (Hc _ beh2 Hse HG).
    - intros H. exact (H _ (stuttering_equivalent_refl _)).
Qed.

Theorem pre_map_equiv_pre_univ_map_proof {St1 St2 : Type} (f : St1 -> St2) (G : property St2) :
    @pre_map_equiv_pre_univ_map_def St1 St2 f G.
Proof.
    unfold pre_map_equiv_pre_univ_map_def.
    intros Hc beh1. split.
    - intros [b2 [Hse HG]] c Hse'.
      exact (Hc b2 c (stuttering_equivalent_trans _ _ _ (stuttering_equivalent_sym _ _ Hse) Hse') HG).
    - intros H. exists (fun n => f (beh1 n)). split; [apply stuttering_equivalent_refl |].
      exact (H _ (stuttering_equivalent_refl _)).
Qed.

Theorem rel_map_impl_pre_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : property St1) :
    @rel_map_impl_pre_map_def St1 St2 r e F.
Proof.
    unfold rel_map_impl_pre_map_def.
    intros Hr beh2 [beh1 [Hse HF]]. exists beh1. split; [| exact HF].
    exact (rel_to_equiv_l r e beh1 beh2 Hr Hse).
Qed.

Theorem pre_univ_map_impl_univ_rel_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : property St1) :
    @pre_univ_map_impl_univ_rel_map_def St1 St2 r e F.
Proof.
    unfold pre_univ_map_impl_univ_rel_map_def.
    intros Hr beh2 H beh1 Hse. exact (H beh1 (rel_to_equiv_l r e beh1 beh2 Hr Hse)).
Qed.

Theorem pre_rel_map_impl_pre_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : property St2) :
    @pre_rel_map_impl_pre_map_def St1 St2 r f G.
Proof.
    unfold pre_rel_map_impl_pre_map_def.
    intros Hr beh1 [beh2 [Hse HG]]. exists beh2. split; [| exact HG].
    exact (rel_to_equiv_r r f beh1 beh2 Hr Hse).
Qed.

Theorem pre_univ_map_impl_pre_univ_rel_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : property St2) :
    @pre_univ_map_impl_pre_univ_rel_map_def St1 St2 r f G.
Proof.
    unfold pre_univ_map_impl_pre_univ_rel_map_def.
    intros Hr beh1 H beh2 Hse. exact (H beh2 (rel_to_equiv_r r f beh1 beh2 Hr Hse)).
Qed.

Theorem map_and_pre_map_proof {St1 St2 : Type} (f : St1 -> St2) (F : property St1) (G : property St2) :
    @map_and_pre_map_def St1 St2 f F G.
Proof.
    unfold map_and_pre_map_def.
    intros beh2 [[beh1 [Hse HF]] HG]. exists beh1. split; [exact Hse |]. split; [exact HF |].
    exists beh2. split; assumption.
Qed.

Theorem rel_map_and_pre_rel_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (F : property St1) (G : property St2) :
    @rel_map_and_pre_rel_map_def St1 St2 r F G.
Proof.
    unfold rel_map_and_pre_rel_map_def.
    intros beh2 [[beh1 [Hse HF]] HG]. exists beh1. split; [exact Hse |]. split; [exact HF |].
    exists beh2. split; assumption.
Qed.

Corollary rel_map_impl_subst_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : property St1) :
    @rel_map_impl_subst_def St1 St2 r e F.
Proof.
    unfold rel_map_impl_subst_def.
    intros Hc Hr beh2 [beh1 [Hse HF]].
    exact (Hc beh1 _ (stuttering_equivalent_sym _ _ (rel_to_equiv_l r e beh1 beh2 Hr Hse)) HF).
Qed.

Corollary rel_map_impl_subst_proj_fst_proof {St1 St2 : Type} (F : property St1) :
    @rel_map_impl_subst_proj_fst_def St1 St2 F.
Proof.
    unfold rel_map_impl_subst_proj_fst_def.
    intros Hc beh2 [beh1 [Hse HF]].
    exact (Hc beh1 _ (stuttering_equivalent_sym _ _ (rel_to_equiv_l _ fst beh1 beh2 (fun s1 s2 H => H) Hse)) HF).
Qed.

Corollary rel_map_impl_subst_proj_snd_proof {St1 St2 : Type} (G : property St2) :
    @rel_map_impl_subst_proj_snd_def St1 St2 G.
Proof.
    unfold rel_map_impl_subst_proj_snd_def.
    intros Hc beh2 [beh1 [Hse HG]].
    exact (Hc beh1 _ (stuttering_equivalent_sym _ _ (rel_to_equiv_l _ snd beh1 beh2 (fun s1 s2 H => H) Hse)) HG).
Qed.

Corollary subst_impl_univ_rel_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : property St1) :
    @subst_impl_univ_rel_map_def St1 St2 r e F.
Proof.
    unfold subst_impl_univ_rel_map_def.
    intros Hc Hr beh2 HF beh1 Hse.
    exact (Hc _ beh1 (rel_to_equiv_l r e beh1 beh2 Hr Hse) HF).
Qed.

Corollary pre_rel_map_impl_subst_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : property St2) :
    @pre_rel_map_impl_subst_def St1 St2 r f G.
Proof.
    unfold pre_rel_map_impl_subst_def.
    intros Hr Hc beh1 [beh2 [Hse HG]].
    exact (Hc beh2 _ (stuttering_equivalent_sym _ _ (rel_to_equiv_r r f beh1 beh2 Hr Hse)) HG).
Qed.

Corollary subst_impl_pre_univ_rel_map_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : property St2) :
    @subst_impl_pre_univ_rel_map_def St1 St2 r f G.
Proof.
    unfold subst_impl_pre_univ_rel_map_def.
    intros Hr Hc beh1 HG beh2 Hse.
    exact (Hc _ beh2 (rel_to_equiv_r r f beh1 beh2 Hr Hse) HG).
Qed.

Theorem map_and_distr_proof {St1 St2 : Type} (f : St1 -> St2) (F G : property St1) :
    @map_and_distr_def St1 St2 f F G.
Proof.
    unfold map_and_distr_def.
    intros beh2 [beh1 [Hse [HF HG]]]. split; exists beh1; split; assumption.
Qed.

Theorem rel_map_and_distr_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (F G : property St1) :
    @rel_map_and_distr_def St1 St2 r F G.
Proof.
    unfold rel_map_and_distr_def.
    intros beh2 [beh1 [Hse [HF HG]]]. split; exists beh1; split; assumption.
Qed.

Theorem map_and_distr_r_proof {St1 St2 : Type} (f : St1 -> St2) (F G : property St1) :
    @map_and_distr_r_def St1 St2 f F G.
Proof.
    unfold map_and_distr_r_def.
    intros beh2 [[beh1 [Hse HF]] HU]. exists beh1. split; [exact Hse |]. split; [exact HF |].
    exact (HU beh1 Hse).
Qed.

Theorem rel_map_and_distr_r_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (F G : property St1) :
    @rel_map_and_distr_r_def St1 St2 r F G.
Proof.
    unfold rel_map_and_distr_r_def.
    intros beh2 [[beh1 [Hse HF]] HU]. exists beh1. split; [exact Hse |]. split; [exact HF |].
    exact (HU beh1 Hse).
Qed.

Theorem map_and_distr_indep_proof {St1 St2 : Type} (f : St1 -> St2) (F G : property St1) :
    @map_and_distr_indep_def St1 St2 f F G.
Proof.
    unfold map_and_distr_indep_def.
    intros H beh2. split.
    - intros [beh1 [Hse [HF HG]]]. split; exists beh1; split; assumption.
    - intros [[beh1 [Hse HF]] HG]. exists beh1. split; [exact Hse |]. split; [exact HF |].
      exact (H beh2 HG beh1 Hse).
Qed.

Theorem rel_map_and_distr_indep_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (F G : property St1) :
    @rel_map_and_distr_indep_def St1 St2 r F G.
Proof.
    unfold rel_map_and_distr_indep_def.
    intros H beh2. split.
    - intros [beh1 [Hse [HF HG]]]. split; exists beh1; split; assumption.
    - intros [[beh1 [Hse HF]] HG]. exists beh1. split; [exact Hse |]. split; [exact HF |].
      exact (H beh2 HG beh1 Hse).
Qed.

Theorem map_impl_proof {St1 St2 : Type} (f : St1 -> St2) (F G : property St1) :
    @map_impl_def St1 St2 f F G.
Proof.
    unfold map_impl_def.
    intros H beh2 [beh1 [Hse HF]]. exists beh1. split; [exact Hse | exact (H beh1 HF)].
Qed.

Theorem rel_map_impl_proof {St1 St2 : Type} (r : St1 -> St2 -> Prop) (F G : property St1) :
    @rel_map_impl_def St1 St2 r F G.
Proof.
    unfold rel_map_impl_def.
    intros H beh2 [beh1 [Hse HF]]. exists beh1. split; [exact Hse | exact (H beh1 HF)].
Qed.


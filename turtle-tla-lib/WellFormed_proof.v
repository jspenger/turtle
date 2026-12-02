(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import PeanoNat Lia.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.WellFormed_def.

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

Lemma util_monotone_surjective_cross (f : nat -> nat) :
    util_monotone f -> util_surjective f ->
        forall k : nat, exists n : nat, f n = k /\ f (S n) = S k.
Proof.
    intros Hm Hs k. destruct (Hs (S k)) as [x Hx].
    assert (H : k < f x) by lia. clear Hx.
    induction x as [| x IH].
    - rewrite (util_monotone_surjective_0 f Hm Hs) in H. lia.
    - destruct (Nat.le_gt_cases (f x) k) as [Hle | Hgt].
      + exists x.
        destruct (util_monotone_surjective_step f Hm Hs x) as [E | E]; split; lia.
      + exact (IH Hgt).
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

Lemma stuttering_equivalent_head {State : Type} (b c : behavior State) :
    util_stuttering_equivalent b c ->
        b 0 = c 0.
Proof.
    intros [f [g [Hf [Hg [Sf [Sg H]]]]]]. pose proof (H 0) as H0.
    rewrite (util_monotone_surjective_0 f Hf Sf) in H0.
    rewrite (util_monotone_surjective_0 g Hg Sg) in H0.
    exact H0.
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

#[local] Lemma util_suffix_sampling (f : nat -> nat) (i : nat) :
    util_monotone f -> util_surjective f ->
        (forall n : nat, f (i + n) - f i <= f (i + S n) - f i)
        /\ (forall y : nat, exists n : nat, f (i + n) - f i = y).
Proof.
    intros Hf Sf. split.
    - intros n. pose proof (Hf (i + n)). rewrite Nat.add_succ_r. lia.
    - intros y. destruct (Sf (f i + y)) as [x Hx].
      destruct (Nat.le_gt_cases i x) as [Hix | Hix].
      + exists (x - i). replace (i + (x - i)) with x by lia. lia.
      + exists 0. pose proof (util_monotone_le f Hf x i (Nat.lt_le_incl _ _ Hix)).
        rewrite Nat.add_0_r. lia.
Qed.

Lemma stuttering_equivalent_suffix {State : Type} (b c : behavior State) :
    util_stuttering_equivalent b c ->
        forall k : nat, exists j : nat,
            util_stuttering_equivalent (util_suffix b j) (util_suffix c k).
Proof.
    intros [f [g [Hf [Hg [Sf [Sg H]]]]]] k. destruct (Sg k) as [i Hi].
    destruct (util_suffix_sampling f i Hf Sf) as [Hf' Sf'].
    destruct (util_suffix_sampling g i Hg Sg) as [Hg' Sg'].
    assert (E : forall n : nat, b (f i + (f (i + n) - f i)) = c (k + (g (i + n) - g i))).
    { intros n.
      pose proof (util_monotone_le f Hf i (i + n) (Nat.le_add_r i n)).
      pose proof (util_monotone_le g Hg i (i + n) (Nat.le_add_r i n)).
      replace (f i + (f (i + n) - f i)) with (f (i + n)) by lia.
      replace (k + (g (i + n) - g i)) with (g (i + n)) by lia.
      exact (H (i + n)). }
    exists (f i), (fun n => f (i + n) - f i), (fun n => g (i + n) - g i). repeat split.
    - exact Hf'.
    - exact Hg'.
    - exact Sf'.
    - exact Sg'.
    - exact E.
Qed.

Lemma stuttering_equivalent_step {State : Type} (b c : behavior State) :
    util_stuttering_equivalent b c ->
        forall k : nat,
            c k = c (S k) \/ (exists j : nat, b j = c k /\ b (S j) = c (S k)).
Proof.
    intros [f [g [Hf [Hg [Sf [Sg H]]]]]] k.
    destruct (util_monotone_surjective_cross g Hg Sg k) as [n [Hn1 Hn2]].
    rewrite <- Hn2, <- Hn1, <- (H n), <- (H (S n)).
    destruct (util_monotone_surjective_step f Hf Sf n) as [E | E].
    - left. rewrite E. reflexivity.
    - right. exists (f n). rewrite E. split; reflexivity.
Qed.

Definition util_reads {State : Type} (l : nat) (P : property State) : Prop :=
    forall b c : behavior State, (forall i : nat, i < l -> b i = c i) -> P b -> P c.

#[local] Lemma util_reads_flip {State : Type} (l : nat) (F : property State) :
    util_reads l F ->
        forall b c : behavior State, (forall i : nat, i < l -> b i = c i) -> F c -> F b.
Proof.
    intros HF b c Hbc. apply (HF c b). intros i Hi. symmetry. exact (Hbc i Hi).
Qed.

#[local] Lemma util_closed_flip {State : Type} (F : property State) :
    util_stuttering_closed F ->
        forall b c : behavior State, util_stuttering_equivalent b c -> F c -> F b.
Proof.
    intros HF b c Hbc. exact (HF c b (stuttering_equivalent_sym b c Hbc)).
Qed.

Lemma reads_weaken {State : Type} (l l' : nat) (P : property State) :
    l <= l' -> util_reads l P -> util_reads l' P.
Proof.
    intros Hl HP b c Hbc. apply (HP b c). intros i Hi. apply Hbc. lia.
Qed.

Lemma reads_stuttering_closed {State : Type} (l : nat) (P : property State) :
    l <= 1 -> util_reads l P -> util_stuttering_closed P.
Proof.
    intros Hl HP b c Hbc H. apply (HP b c); [| exact H].
    intros i Hi. replace i with 0 by lia. exact (stuttering_equivalent_head b c Hbc).
Qed.

Lemma lift0_reads {State : Type} (p : Prop) :
    util_reads 0 (@Lift0 State p).
Proof.
    intros b c _ H. exact H.
Qed.

Lemma lift1_reads {State : Type} (p : State -> Prop) :
    util_reads 1 (Lift1 p).
Proof.
    intros b c Hbc H. unfold Lift1 in *. rewrite <- (Hbc 0 (Nat.lt_0_succ 0)). exact H.
Qed.

Lemma lift2_reads {State : Type} (a : State -> State -> Prop) :
    util_reads 2 (Lift2 a).
Proof.
    intros b c Hbc H. unfold Lift2 in *.
    rewrite <- (Hbc 0 (Nat.lt_0_succ 1)), <- (Hbc 1 (Nat.lt_succ_diag_r 1)). exact H.
Qed.

Lemma unchanged_reads {State V : Type} (e : State -> V) :
    util_reads 2 (Unchanged e).
Proof.
    exact (lift2_reads (fun s s' => e s = e s')).
Qed.

Lemma prime_reads {State : Type} (l : nat) (F : property State) :
    util_reads l F -> util_reads (S l) (Prime F).
Proof.
    intros HF b c Hbc H. unfold Prime.
    apply (HF (util_suffix b 1) (util_suffix c 1)); [| exact H].
    intros i Hi. unfold util_suffix. apply Hbc. lia.
Qed.

Lemma not_reads {State : Type} (l : nat) (F : property State) :
    util_reads l F -> util_reads l (Not F).
Proof.
    intros HF b c Hbc HnF HFc. exact (HnF (util_reads_flip l F HF b c Hbc HFc)).
Qed.

Lemma and_reads {State : Type} (l : nat) (F G : property State) :
    util_reads l F -> util_reads l G -> util_reads l (And F G).
Proof.
    intros HF HG b c Hbc [HFb HGb]. split.
    - exact (HF b c Hbc HFb).
    - exact (HG b c Hbc HGb).
Qed.

Lemma or_reads {State : Type} (l : nat) (F G : property State) :
    util_reads l F -> util_reads l G -> util_reads l (Or F G).
Proof.
    intros HF HG b c Hbc [HFb | HGb].
    - left. exact (HF b c Hbc HFb).
    - right. exact (HG b c Hbc HGb).
Qed.

Lemma implication_reads {State : Type} (l : nat) (F G : property State) :
    util_reads l F -> util_reads l G -> util_reads l (Implication F G).
Proof.
    intros HF HG b c Hbc HFG HFc.
    exact (HG b c Hbc (HFG (util_reads_flip l F HF b c Hbc HFc))).
Qed.

Lemma iff_reads {State : Type} (l : nat) (F G : property State) :
    util_reads l F -> util_reads l G -> util_reads l (Iff F G).
Proof.
    intros HF HG b c Hbc [HFG HGF]. split.
    - intros HFc. exact (HG b c Hbc (HFG (util_reads_flip l F HF b c Hbc HFc))).
    - intros HGc. exact (HF b c Hbc (HGF (util_reads_flip l G HG b c Hbc HGc))).
Qed.

Lemma exists_reads {State T : Type} (l : nat) (F : T -> property State) :
    (forall x : T, util_reads l (F x)) -> util_reads l (Exists F).
Proof.
    intros HF b c Hbc [x Hx]. exists x. exact (HF x b c Hbc Hx).
Qed.

Lemma forall_reads {State T : Type} (l : nat) (F : T -> property State) :
    (forall x : T, util_reads l (F x)) -> util_reads l (Forall F).
Proof.
    intros HF b c Hbc H x. exact (HF x b c Hbc (H x)).
Qed.

Lemma stutter_reads {State V : Type} (A : property State) (e : State -> V) :
    util_reads 2 A -> util_reads 2 (Stutter A e).
Proof.
    intros HA. exact (or_reads 2 A (Unchanged e) HA (unchanged_reads e)).
Qed.

Lemma nonstutter_reads {State V : Type} (A : property State) (e : State -> V) :
    util_reads 2 A -> util_reads 2 (NonStutter A e).
Proof.
    intros HA.
    exact (and_reads 2 A (Not (Unchanged e)) HA (not_reads 2 (Unchanged e) (unchanged_reads e))).
Qed.

Lemma enabled_reads {State : Type} (F : property State) :
    util_reads 1 (Enabled F).
Proof.
    intros b c Hbc [beh' [Hb HF]]. exists beh'. split.
    - rewrite Hb. exact (Hbc 0 (Nat.lt_0_succ 0)).
    - exact HF.
Qed.

Lemma enabled_stuttering_closed {State : Type} (F : property State) :
    util_stuttering_closed (Enabled F).
Proof.
    exact (reads_stuttering_closed 1 (Enabled F) (Nat.le_refl 1) (enabled_reads F)).
Qed.

Lemma always_stuttering_closed {State : Type} (F : property State) :
    util_stuttering_closed F -> util_stuttering_closed (Always F).
Proof.
    intros HF b c Hbc H k.
    destruct (stuttering_equivalent_suffix b c Hbc k) as [j Hjk].
    exact (HF _ _ Hjk (H j)).
Qed.

Lemma eventually_stuttering_closed {State : Type} (F : property State) :
    util_stuttering_closed F -> util_stuttering_closed (Eventually F).
Proof.
    intros HF b c Hbc [j Hj].
    destruct (stuttering_equivalent_suffix c b (stuttering_equivalent_sym b c Hbc) j)
        as [k Hkj].
    exists k. exact (util_closed_flip F HF _ _ Hkj Hj).
Qed.

#[local] Lemma util_suffix_agree2 {State : Type} (b c : behavior State) (j k : nat) :
    b j = c k -> b (S j) = c (S k) ->
        forall i : nat, i < 2 -> util_suffix b j i = util_suffix c k i.
Proof.
    intros H0 H1 i Hi. unfold util_suffix. destruct i as [| [| i]].
    - rewrite !Nat.add_0_r. exact H0.
    - rewrite !Nat.add_1_r. exact H1.
    - exfalso. lia.
Qed.

Lemma always_stutter_stuttering_closed {State V : Type} (A : property State) (e : State -> V) :
    util_reads 2 A -> util_stuttering_closed (Always (Stutter A e)).
Proof.
    intros HA b c Hbc H k.
    destruct (stuttering_equivalent_step b c Hbc k) as [E | [j [E0 E1]]].
    - right. unfold Unchanged, Lift2, util_suffix.
      rewrite Nat.add_0_r, Nat.add_1_r, E. reflexivity.
    - exact (stutter_reads A e HA (util_suffix b j) (util_suffix c k)
        (util_suffix_agree2 b c j k E0 E1) (H j)).
Qed.

Lemma eventually_nonstutter_stuttering_closed {State V : Type} (A : property State) (e : State -> V) :
    util_reads 2 A -> util_stuttering_closed (Eventually (NonStutter A e)).
Proof.
    intros HA b c Hbc [j Hj].
    destruct (stuttering_equivalent_step c b (stuttering_equivalent_sym b c Hbc) j)
        as [E | [k [E0 E1]]].
    - exfalso. destruct Hj as [_ HU]. apply HU. unfold Unchanged, Lift2, util_suffix.
      rewrite Nat.add_0_r, Nat.add_1_r, E. reflexivity.
    - exists k. exact (nonstutter_reads A e HA (util_suffix b j) (util_suffix c k)
        (util_suffix_agree2 b c j k (eq_sym E0) (eq_sym E1)) Hj).
Qed.

Lemma not_stuttering_closed {State : Type} (F : property State) :
    util_stuttering_closed F -> util_stuttering_closed (Not F).
Proof.
    intros HF b c Hbc HnF HFc. exact (HnF (util_closed_flip F HF b c Hbc HFc)).
Qed.

Lemma and_stuttering_closed {State : Type} (F G : property State) :
    util_stuttering_closed F -> util_stuttering_closed G -> util_stuttering_closed (And F G).
Proof.
    intros HF HG b c Hbc [HFb HGb]. split.
    - exact (HF b c Hbc HFb).
    - exact (HG b c Hbc HGb).
Qed.

Lemma or_stuttering_closed {State : Type} (F G : property State) :
    util_stuttering_closed F -> util_stuttering_closed G -> util_stuttering_closed (Or F G).
Proof.
    intros HF HG b c Hbc [HFb | HGb].
    - left. exact (HF b c Hbc HFb).
    - right. exact (HG b c Hbc HGb).
Qed.

Lemma implication_stuttering_closed {State : Type} (F G : property State) :
    util_stuttering_closed F -> util_stuttering_closed G ->
        util_stuttering_closed (Implication F G).
Proof.
    intros HF HG b c Hbc HFG HFc.
    exact (HG b c Hbc (HFG (util_closed_flip F HF b c Hbc HFc))).
Qed.

Lemma iff_stuttering_closed {State : Type} (F G : property State) :
    util_stuttering_closed F -> util_stuttering_closed G -> util_stuttering_closed (Iff F G).
Proof.
    intros HF HG b c Hbc [HFG HGF]. split.
    - intros HFc. exact (HG b c Hbc (HFG (util_closed_flip F HF b c Hbc HFc))).
    - intros HGc. exact (HF b c Hbc (HGF (util_closed_flip G HG b c Hbc HGc))).
Qed.

Lemma exists_stuttering_closed {State T : Type} (F : T -> property State) :
    (forall x : T, util_stuttering_closed (F x)) -> util_stuttering_closed (Exists F).
Proof.
    intros HF b c Hbc [x Hx]. exists x. exact (HF x b c Hbc Hx).
Qed.

Lemma forall_stuttering_closed {State T : Type} (F : T -> property State) :
    (forall x : T, util_stuttering_closed (F x)) -> util_stuttering_closed (Forall F).
Proof.
    intros HF b c Hbc H x. exact (HF x b c Hbc (H x)).
Qed.

Lemma ifthenelse_stuttering_closed {State : Type} (A F G : property State) :
    util_stuttering_closed A -> util_stuttering_closed F -> util_stuttering_closed G ->
        util_stuttering_closed (IfThenElse A F G).
Proof.
    intros HA HF HG.
    exact (and_stuttering_closed _ _ (implication_stuttering_closed A F HA HF)
        (implication_stuttering_closed (Not A) G (not_stuttering_closed A HA) HG)).
Qed.

Lemma leadsto_eventually_stuttering_closed {State : Type} (F G : property State) :
    util_stuttering_closed F -> util_stuttering_closed (Eventually G) ->
        util_stuttering_closed (LeadsTo F G).
Proof.
    intros HF HG. unfold LeadsTo. apply always_stuttering_closed.
    exact (implication_stuttering_closed F (Eventually G) HF HG).
Qed.

Lemma leadsto_stuttering_closed {State : Type} (F G : property State) :
    util_stuttering_closed F -> util_stuttering_closed G -> util_stuttering_closed (LeadsTo F G).
Proof.
    intros HF HG.
    exact (leadsto_eventually_stuttering_closed F G HF (eventually_stuttering_closed G HG)).
Qed.

Lemma weak_fairness_stuttering_closed {State V : Type} (e : State -> V) (A : property State) :
    util_reads 2 A -> util_stuttering_closed (WeakFairness e A).
Proof.
    intros HA. unfold WeakFairness. apply leadsto_eventually_stuttering_closed.
    - apply always_stuttering_closed. exact (enabled_stuttering_closed (NonStutter A e)).
    - exact (eventually_nonstutter_stuttering_closed A e HA).
Qed.

Lemma strong_fairness_stuttering_closed {State V : Type} (e : State -> V) (A : property State) :
    util_reads 2 A -> util_stuttering_closed (StrongFairness e A).
Proof.
    intros HA. unfold StrongFairness. apply leadsto_eventually_stuttering_closed.
    - apply always_stuttering_closed. apply eventually_stuttering_closed.
      exact (enabled_stuttering_closed (NonStutter A e)).
    - exact (eventually_nonstutter_stuttering_closed A e HA).
Qed.

Lemma refinement_mapping_stuttering_closed {State1 State2 : Type} (r : State1 -> State2) (F : property State1) :
    util_stuttering_closed (Map r F).
Proof.
    intros b c Hbc [beh1 [Hb HF]]. exists beh1. split.
    - exact (stuttering_equivalent_trans _ _ _ Hb Hbc).
    - exact HF.
Qed.

Lemma corefinement_mapping_stuttering_closed {State1 State2 : Type} (r : State1 -> State2) (F : property State1) :
    util_stuttering_closed (UniversalMap r F).
Proof.
    intros b c Hbc H beh1 Hc.
    exact (H beh1 (stuttering_equivalent_trans _ _ _ Hc (stuttering_equivalent_sym _ _ Hbc))).
Qed.

Lemma refinement_mapping0_stuttering_closed {State1 State2 : Type} (R : State1 -> State2 -> Prop) (F : property State1) :
    util_stuttering_closed (RelMap R F).
Proof.
    intros b c Hbc [beh1 [Hb HF]]. exists beh1. split.
    - exact (stuttering_equivalent0_trans R beh1 b c Hb Hbc).
    - exact HF.
Qed.

Lemma corefinement_mapping0_stuttering_closed {State1 State2 : Type} (R : State1 -> State2 -> Prop) (F : property State1) :
    util_stuttering_closed (UniversalRelMap R F).
Proof.
    intros b c Hbc H beh1 Hc.
    exact (H beh1 (stuttering_equivalent0_trans R beh1 c b Hc (stuttering_equivalent_sym _ _ Hbc))).
Qed.

Definition util_level {State : Type} (l : nat) (P : property State) : Prop :=
    match l with
    | 0 | 1 | 2 => util_reads l P
    | _ => util_stuttering_closed P
    end.

Lemma level_reads {State : Type} (l : nat) (F : property State) :
    l <= 1 -> util_level l F -> util_reads l F.
Proof.
    intros Hl H. destruct l as [| [| l]]; [exact H | exact H | lia].
Qed.

Theorem wellformed_stuttering_closed_proof {State : Type} (F : property State) :
    @wellformed_stuttering_closed_def State F.
Proof.
    unfold wellformed_stuttering_closed_def.
    enough (Hl : forall (l : nat) (F : property State), WellFormedN l F -> util_level l F)
        by (intros H; exact (Hl 3 F H)).
    clear F. intros l F H. induction H as
        [ l l' F Hl Hll' Hl' HF IHF | l F Hle HF IHF
        | p | p | a
        | F HF IHF | F HF IHF | l F HF IHF
        | l F HF IHF
        | l F G HF IHF HG IHG | l F G HF IHF HG IHG
        | l F G HF IHF HG IHG | l F G HF IHF HG IHG
        | l T F HF IHF | l T F HF IHF
        | V e
        | F G HF IHF HG IHG
        | V F e HF IHF | V F e HF IHF | V F e HF IHF | V F e HF IHF
        | P F G HP IHP HF IHF HG IHG
        | V e F HF IHF | V e F HF IHF
        | State1 r F | State1 r F | State1 r F | State1 r F ].
    - destruct l' as [| [| [| [| l']]]]; [| | | | lia].
      1-3: exact (reads_weaken l _ F Hll' (level_reads l F Hl IHF)).
      exact (reads_stuttering_closed l F Hl (level_reads l F Hl IHF)).
    - apply (reads_weaken (S l) 2 (F ')%tla); [lia |].
      exact (prime_reads l F (level_reads l F Hle IHF)).
    - exact (lift0_reads p).
    - exact (lift1_reads p).
    - exact (lift2_reads a).
    - exact (always_stuttering_closed F IHF).
    - exact (eventually_stuttering_closed F IHF).
    - exact (enabled_reads F).
    - destruct l as [| [| [| l]]]; unfold util_level in *.
      1-3: exact (not_reads _ F IHF).
      exact (not_stuttering_closed F IHF).
    - destruct l as [| [| [| l]]]; unfold util_level in *.
      1-3: exact (and_reads _ F G IHF IHG).
      exact (and_stuttering_closed F G IHF IHG).
    - destruct l as [| [| [| l]]]; unfold util_level in *.
      1-3: exact (or_reads _ F G IHF IHG).
      exact (or_stuttering_closed F G IHF IHG).
    - destruct l as [| [| [| l]]]; unfold util_level in *.
      1-3: exact (implication_reads _ F G IHF IHG).
      exact (implication_stuttering_closed F G IHF IHG).
    - destruct l as [| [| [| l]]]; unfold util_level in *.
      1-3: exact (iff_reads _ F G IHF IHG).
      exact (iff_stuttering_closed F G IHF IHG).
    - destruct l as [| [| [| l]]]; unfold util_level in *.
      1-3: exact (exists_reads _ F IHF).
      exact (exists_stuttering_closed F IHF).
    - destruct l as [| [| [| l]]]; unfold util_level in *.
      1-3: exact (forall_reads _ F IHF).
      exact (forall_stuttering_closed F IHF).
    - exact (unchanged_reads e).
    - exact (leadsto_stuttering_closed F G IHF IHG).
    - exact (stutter_reads F e IHF).
    - exact (always_stutter_stuttering_closed F e IHF).
    - exact (nonstutter_reads F e IHF).
    - exact (eventually_nonstutter_stuttering_closed F e IHF).
    - exact (ifthenelse_stuttering_closed P F G IHP IHF IHG).
    - exact (weak_fairness_stuttering_closed e F IHF).
    - exact (strong_fairness_stuttering_closed e F IHF).
    - exact (refinement_mapping_stuttering_closed r F).
    - exact (corefinement_mapping_stuttering_closed r F).
    - exact (refinement_mapping0_stuttering_closed r F).
    - exact (corefinement_mapping0_stuttering_closed r F).
Qed.

Theorem kanonical_wellformed_proof {State : Type} (F : property State) :
    @kanonical_wellformed_def State F.
Proof.
    unfold kanonical_wellformed_def.
    intros H.
    induction H as [I HI | V N e HN | V F e HF | V F e HF | F G HF IHF HG IHG].
    - refine (wf_weaken 1 3 I _ _ _ HI); lia.
    - exact (wf_always_stutter N e HN).
    - exact (wf_weak_fairness e F HF).
    - exact (wf_strong_fairness e F HF).
    - exact (wf_land 3 F G IHF IHG).
Qed.

Corollary kanonical_stuttering_closed_proof {State : Type} (F : property State) :
    @kanonical_stuttering_closed_def State F.
Proof.
    unfold kanonical_stuttering_closed_def.
    intros H. exact (wellformed_stuttering_closed_proof F (kanonical_wellformed_proof F H)).
Qed.


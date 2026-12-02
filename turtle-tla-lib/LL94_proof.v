(* SPDX-License-Identifier: NoAssertionLicense *)
(* GENERATED_BY_AI: CLAUDE_FABLE_5_2 OR OPUS_5_5 *)

Require Import PeanoNat Lia.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.LL94_def.

Lemma util_suffix_shift {State : Type} (beh : behavior State) (n m : nat) :
    util_suffix (util_suffix beh n) m = util_suffix beh (n + m).
Proof.
    revert beh. induction n as [| n IH]; intros beh.
    - reflexivity.
    - exact (IH (util_suffix beh 1)).
Qed.

Lemma always_suffix_le {State : Type} (F : property State) (beh : behavior State) (n : nat) :
    Always F (util_suffix beh n) ->
        forall k : nat, n <= k -> F (util_suffix beh k).
Proof.
    intros H k Hnk. replace k with (n + (k - n)) by lia.
    rewrite <- util_suffix_shift. exact (H (k - n)).
Qed.

Lemma prime_suffix {State : Type} (F : property State) (beh : behavior State) (k : nat) :
    Prime F (util_suffix beh k) = F (util_suffix beh (S k)).
Proof.
    unfold Prime. rewrite util_suffix_shift, Nat.add_1_r. reflexivity.
Qed.

Lemma STL1_proof {State : Type} (F : property State) :
    @STL1_def State F.
Proof.
    unfold STL1_def.
    intros HF beh k. exact (HF (util_suffix beh k)).
Qed.

Lemma STL2_proof {State : Type} (F : property State) :
    @STL2_def State F.
Proof.
    unfold STL2_def.
    intros beh HF. exact (HF 0).
Qed.

Lemma STL3_proof {State : Type} (F : property State) :
    @STL3_def State F.
Proof.
    unfold STL3_def.
    intros _ beh. split.
    - intros HF k. exact (HF k 0).
    - intros HF k m. rewrite util_suffix_shift. exact (HF (k + m)).
Qed.

Lemma STL4_proof {State : Type} (F G : property State) :
    @STL4_def State F G.
Proof.
    unfold STL4_def.
    intros HFG beh HF k. exact (HFG (util_suffix beh k) (HF k)).
Qed.

Lemma STL5_proof {State : Type} (F G : property State) :
    @STL5_def State F G.
Proof.
    unfold STL5_def.
    intros beh. split.
    - intros HFG. split.
        + intros k. exact (proj1 (HFG k)).
        + intros k. exact (proj2 (HFG k)).
    - intros [HF HG] k. exact (conj (HF k) (HG k)).
Qed.

Lemma STL6_proof {State : Type} (F G : property State) :
    @STL6_def State F G.
Proof.
    unfold STL6_def.
    intros _ beh. split.
    - intros [[n Hn] [m Hm]]. exists (Nat.max n m). intros k.
        rewrite util_suffix_shift. split.
        + apply (always_suffix_le F beh n Hn). lia.
        + apply (always_suffix_le G beh m Hm). lia.
    - intros [n Hn]. split.
        + exists n. intros k. exact (proj1 (Hn k)).
        + exists n. intros k. exact (proj2 (Hn k)).
Qed.

Lemma LATTICE_proof {State : Type} (T : Type) (wf_rel : T -> T -> Prop) (F : property State) (H : T -> property State) (G : property State) :
    @LATTICE_def State T wf_rel F H G.
Proof.
    unfold LATTICE_def.
    intros [_ [_ [Hwf Hprem]]] beh HF k [c Hc]. revert k Hc.
    induction c as [c IHc] using (well_founded_induction Hwf). intros k Hc.
    destruct (Hprem beh HF c k Hc) as [j [HG | [d [Hlt Hd]]]].
    - exists j. exact HG.
    - rewrite util_suffix_shift in Hd.
        destruct (IHc d Hlt (k + j) Hd) as [i HG].
        rewrite util_suffix_shift in HG. exists (j + i).
        rewrite util_suffix_shift, Nat.add_assoc. exact HG.
Qed.

Lemma STL4_2_proof {State : Type} (F G : property State) :
    @STL4_2_def State F G.
Proof.
    unfold STL4_2_def.
    intros beh HFG HF k. exact (HFG k (HF k)).
Qed.

Lemma _R1_proof {State : Type} (F G : property State) :
    @_R1_def State F G.
Proof.
    unfold _R1_def.
    intros HFG HF beh. exact (HFG beh (STL1_proof F HF beh)).
Qed.

Lemma _R2_proof {State : Type} (F G : property State) :
    @_R2_def State F G.
Proof.
    unfold _R2_def.
    intros HFG HF beh. exact (HFG beh (HF beh)).
Qed.

Lemma TLA1_proof {State : Type} {V : Type} (P : property State) (f : State -> V) :
    @TLA1_def State V P f.
Proof.
    unfold TLA1_def.
    intros _ Hstep beh. split.
    - intros HP. split.
        + exact (HP 0).
        + intros k. left. intros _. rewrite prime_suffix. exact (HP (S k)).
    - intros [HP0 Hbox] k. induction k as [| k IH].
        + exact HP0.
        + rewrite <- prime_suffix. destruct (Hbox k) as [Himp | Hunch].
            * exact (Himp IH).
            * exact (Hstep (util_suffix beh k) (conj IH Hunch)).
Qed.

Lemma TLA2_proof {State : Type} {Vf Vg : Type} (P A Q B : property State) (f : State -> Vf) (g : State -> Vg) :
    @TLA2_def State Vf Vg P A Q B f g.
Proof.
    unfold TLA2_def.
    intros Hsim beh [HP HA]. split.
    - intros k. exact (proj1 (Hsim (util_suffix beh k) (conj (HP k) (HA k)))).
    - intros k. exact (proj2 (Hsim (util_suffix beh k) (conj (HP k) (HA k)))).
Qed.

Lemma INV1_proof {State : Type} {V : Type} (I N : property State) (f : State -> V) :
    @INV1_def State V I N f.
Proof.
    unfold INV1_def.
    intros _ Hstep beh [HI HN] k. induction k as [| k IH].
    - exact HI.
    - rewrite <- prime_suffix.
        exact (Hstep (util_suffix beh k) (conj IH (HN k))).
Qed.

Lemma INV2_proof {State : Type} {V : Type} (I N : property State) (f : State -> V) :
    @INV2_def State V I N f.
Proof.
    unfold INV2_def.
    intros _ beh HI. split.
    - intros HN k. destruct (HN k) as [HNk | Hunch].
        + left. refine (conj HNk (conj (HI k) _)).
            rewrite prime_suffix. exact (HI (S k)).
        + right. exact Hunch.
    - intros HN k. destruct (HN k) as [[HNk _] | Hunch].
        + left. exact HNk.
        + right. exact Hunch.
Qed.

Lemma F1_proof {State : Type} {T : Type} (F : T -> property State) (e : T) :
    @F1_def State T F e.
Proof.
    unfold F1_def.
    intros beh HF. exists e. exact HF.
Qed.

Lemma F2_proof {State : Type} {T : Type} (F : T -> property State) (G : property State) :
    @F2_def State T F G.
Proof.
    unfold F2_def.
    intros HFG beh [c HF]. exact (HFG beh c HF).
Qed.


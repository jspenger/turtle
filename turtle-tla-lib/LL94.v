(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

Require Export turtle.tla.lib.LL94_def.
Require turtle.tla.lib.LL94_proof.

Section ll94.

Context {State : Type}.
#[local] Notation prop := (property State).

Lemma STL1 (F : prop) :
    @STL1_def State F.
Proof.
exact (@LL94_proof.STL1_proof State F).
Qed.
Print Assumptions STL1.

Lemma STL2 (F : prop) :
    @STL2_def State F.
Proof.
exact (@LL94_proof.STL2_proof State F).
Qed.
Print Assumptions STL2.

Lemma STL3 (F : prop) :
    @STL3_def State F.
Proof.
exact (@LL94_proof.STL3_proof State F).
Qed.
Print Assumptions STL3.

Lemma STL4 (F G : prop) :
    @STL4_def State F G.
Proof.
exact (@LL94_proof.STL4_proof State F G).
Qed.
Print Assumptions STL4.

Lemma STL5 (F G : prop) :
    @STL5_def State F G.
Proof.
exact (@LL94_proof.STL5_proof State F G).
Qed.
Print Assumptions STL5.

Lemma STL6 (F G : prop) :
    @STL6_def State F G.
Proof.
exact (@LL94_proof.STL6_proof State F G).
Qed.
Print Assumptions STL6.

Lemma LATTICE (T : Type) (wf_rel : T -> T -> Prop) (F : prop) (H : T -> prop) (G : prop) :
    @LATTICE_def State T wf_rel F H G.
Proof.
exact (@LL94_proof.LATTICE_proof State T wf_rel F H G).
Qed.
Print Assumptions LATTICE.

Lemma STL4_2 (F G : prop) :
    @STL4_2_def State F G.
Proof.
exact (@LL94_proof.STL4_2_proof State F G).
Qed.
Print Assumptions STL4_2.

Lemma _R1 (F G : prop) :
    @_R1_def State F G.
Proof.
exact (@LL94_proof._R1_proof State F G).
Qed.
Print Assumptions _R1.

Lemma _R2 (F G : prop) :
    @_R2_def State F G.
Proof.
exact (@LL94_proof._R2_proof State F G).
Qed.
Print Assumptions _R2.

Lemma TLA1 {V : Type} (P : prop) (f : State -> V) :
    @TLA1_def State V P f.
Proof.
exact (@LL94_proof.TLA1_proof State V P f).
Qed.
Print Assumptions TLA1.

Lemma TLA2 {Vf Vg : Type} (P A Q B : prop) (f : State -> Vf) (g : State -> Vg) :
    @TLA2_def State Vf Vg P A Q B f g.
Proof.
exact (@LL94_proof.TLA2_proof State Vf Vg P A Q B f g).
Qed.
Print Assumptions TLA2.

Lemma INV1 {V : Type} (I N : prop) (f : State -> V) :
    @INV1_def State V I N f.
Proof.
exact (@LL94_proof.INV1_proof State V I N f).
Qed.
Print Assumptions INV1.

Lemma INV2 {V : Type} (I N : prop) (f : State -> V) :
    @INV2_def State V I N f.
Proof.
exact (@LL94_proof.INV2_proof State V I N f).
Qed.
Print Assumptions INV2.

Lemma F1 {T : Type} (F : T -> prop) (e : T) :
    @F1_def State T F e.
Proof.
exact (@LL94_proof.F1_proof State T F e).
Qed.
Print Assumptions F1.

Lemma F2 {T : Type} (F : T -> prop) (G : prop) :
    @F2_def State T F G.
Proof.
exact (@LL94_proof.F2_proof State T F G).
Qed.
Print Assumptions F2.

End ll94.

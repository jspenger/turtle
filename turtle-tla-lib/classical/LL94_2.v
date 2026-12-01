(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

Require Export turtle.tla.lib.classical.LL94_2_def.
Require turtle.tla.lib.classical.LL94_2_proof.

Section ll94_2.

Context {State : Type}.
#[local] Notation prop := (property State).

Lemma WF1 {V : Type} (P Q N A : prop) (f : State -> V) :
    @WF1_def State V P Q N A f.
Proof.
exact (@classical.LL94_2_proof.WF1_proof State V P Q N A f).
Qed.
Print Assumptions WF1.

Lemma WF2 {Vf Vg : Type} (N M A B P F : prop) (f : State -> Vf) (g : State -> Vg) :
    @WF2_def State Vf Vg N M A B P F f g.
Proof.
exact (@classical.LL94_2_proof.WF2_proof State Vf Vg N M A B P F f g).
Qed.
Print Assumptions WF2.

Lemma SF1 {V : Type} (P Q N A F : prop) (f : State -> V) :
    @SF1_def State V P Q N A F f.
Proof.
exact (@classical.LL94_2_proof.SF1_proof State V P Q N A F f).
Qed.
Print Assumptions SF1.

Lemma SF2 {Vf Vg : Type} (N M A B P F : prop) (f : State -> Vf) (g : State -> Vg) :
    @SF2_def State Vf Vg N M A B P F f g.
Proof.
exact (@classical.LL94_2_proof.SF2_proof State Vf Vg N M A B P F f g).
Qed.
Print Assumptions SF2.

End ll94_2.

Lemma FF4 {Id Var : Type} (x : Id) (F G : property (classical.LL94_2_def.State Id Var)) :
    @FF4_def Id Var x F G.
Proof.
exact (@classical.LL94_2_proof.FF4_proof Id Var x F G).
Qed.
Print Assumptions FF4.

(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.classical.LL94_2_def.

#[local] Open Scope tla_scope.

Section ll94_2.

Context {State : Type}.
#[local] Notation prop := (property State).

Lemma WF1_proof {V : Type} (P Q N A : prop) (f : State -> V) :
    @WF1_def State V P Q N A f.
Proof.
(* TODO *) Admitted.

Lemma WF2_proof {Vf Vg : Type} (N M A B P F : prop) (f : State -> Vf) (g : State -> Vg) :
    @WF2_def State Vf Vg N M A B P F f g.
Proof.
(* TODO *) Admitted.

Lemma SF1_proof {V : Type} (P Q N A F : prop) (f : State -> V) :
    @SF1_def State V P Q N A F f.
Proof.
(* TODO *) Admitted.

Lemma SF2_proof {Vf Vg : Type} (N M A B P F : prop) (f : State -> Vf) (g : State -> Vg) :
    @SF2_def State Vf Vg N M A B P F f g.
Proof.
(* TODO *) Admitted.

End ll94_2.

Lemma FF4_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF4_def Id Var x F G.
Proof.
(* TODO *) Admitted.

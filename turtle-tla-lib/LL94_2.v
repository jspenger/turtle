(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

Require Export turtle.tla.lib.LL94_2_def.
Require turtle.tla.lib.LL94_2_proof.

Lemma equal_up_to_x_refl {Id Var : Type} (x : Id) (s : LL94_2_def.State Id Var) :
    @equal_up_to_x_refl_def Id Var x s.
Proof.
exact (@LL94_2_proof.equal_up_to_x_refl_proof Id Var x s).
Qed.
Print Assumptions equal_up_to_x_refl.

Lemma EE1 {Id Var : Type} (x : Id) (F : property (LL94_2_def.State Id Var)) :
    @EE1_def Id Var x F.
Proof.
exact (@LL94_2_proof.EE1_proof Id Var x F).
Qed.
Print Assumptions EE1.

Lemma EE2 {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE2_def Id Var x F G.
Proof.
exact (@LL94_2_proof.EE2_proof Id Var x F G).
Qed.
Print Assumptions EE2.

Lemma EE3 {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE3_def Id Var x F G.
Proof.
exact (@LL94_2_proof.EE3_proof Id Var x F G).
Qed.
Print Assumptions EE3.

Lemma EE4 {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE4_def Id Var x F G.
Proof.
exact (@LL94_2_proof.EE4_proof Id Var x F G).
Qed.
Print Assumptions EE4.

Lemma FF1 {Id Var : Type} (x : Id) (F : property (LL94_2_def.State Id Var)) :
    @FF1_def Id Var x F.
Proof.
exact (@LL94_2_proof.FF1_proof Id Var x F).
Qed.
Print Assumptions FF1.

Lemma FF2 {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF2_def Id Var x F G.
Proof.
exact (@LL94_2_proof.FF2_proof Id Var x F G).
Qed.
Print Assumptions FF2.

Lemma FF3 {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF3_def Id Var x F G.
Proof.
exact (@LL94_2_proof.FF3_proof Id Var x F G).
Qed.
Print Assumptions FF3.

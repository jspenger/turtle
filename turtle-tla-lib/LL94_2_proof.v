(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.LL94_2_def.

#[local] Open Scope tla_scope.

Lemma equal_up_to_x_refl_proof {Id Var : Type} (x : Id) (s : LL94_2_def.State Id Var) :
    @equal_up_to_x_refl_def Id Var x s.
Proof. intros y _. reflexivity. Qed.

Lemma EE1_proof {Id Var : Type} (x : Id) (F : property (LL94_2_def.State Id Var)) :
    @EE1_def Id Var x F.
Proof.
(* TODO *) Admitted.

Lemma EE2_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE2_def Id Var x F G.
Proof.
(* TODO *) Admitted.

Lemma EE3_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE3_def Id Var x F G.
Proof.
(* TODO *) Admitted.

Lemma EE4_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @EE4_def Id Var x F G.
Proof.
(* TODO *) Admitted.

Lemma FF1_proof {Id Var : Type} (x : Id) (F : property (LL94_2_def.State Id Var)) :
    @FF1_def Id Var x F.
Proof.
(* TODO *) Admitted.

Lemma FF2_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF2_def Id Var x F G.
Proof.
(* TODO *) Admitted.

Lemma FF3_proof {Id Var : Type} (x : Id) (F G : property (LL94_2_def.State Id Var)) :
    @FF3_def Id Var x F G.
Proof.
(* TODO *) Admitted.

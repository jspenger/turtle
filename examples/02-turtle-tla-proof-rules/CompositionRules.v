(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.

Require Export turtle.examples.proofrules.CompositionRules_def.
Require turtle.examples.proofrules.CompositionRules_proof.

Lemma property_implies_closure {State : Type} (F : property State) :
    @property_implies_closure_def State F.
Proof.
exact (@CompositionRules_proof.property_implies_closure_proof State F).
Qed.
Print Assumptions property_implies_closure.

Lemma machine_closed_def_iff {State : Type} (F L : property State) :
    @machine_closed_def_iff_def State F L.
Proof.
exact (@CompositionRules_proof.machine_closed_def_iff_proof State F L).
Qed.
Print Assumptions machine_closed_def_iff.

Section rules.

Context {State : Type}.
#[local] Notation prop := (property State).

Theorem Decomposition0 (E Ml M : nat -> prop) :
    @Decomposition0_def State E Ml M.
Proof.
exact (@CompositionRules_proof.Decomposition0_proof State E Ml M).
Qed.
Print Assumptions Decomposition0.

#[local] Example ex_01 (Ml0 M0 Ml1 M1 : prop) :
    @CompositionRules_def.ex_01_def State Ml0 M0 Ml1 M1.
Proof.
exact (@CompositionRules_proof.ex_01_proof State Ml0 M0 Ml1 M1).
Qed.
Print Assumptions ex_01.

Corollary Decomposition1 (dep : nat -> nat -> Prop) (E Ml M : nat -> prop) :
    @Decomposition1_def State dep E Ml M.
Proof.
exact (@CompositionRules_proof.Decomposition1_proof State dep E Ml M).
Qed.
Print Assumptions Decomposition1.

Corollary Decomposition2 {State2 : Type} (r : State -> State2 -> Prop) (E : nat -> property State2) (Ml : nat -> property State) (M : nat -> property State2) :
    @Decomposition2_def State State2 r E Ml M.
Proof.
exact (@CompositionRules_proof.Decomposition2_proof State State2 r E Ml M).
Qed.
Print Assumptions Decomposition2.

Theorem Composition0 (E M : prop) (E_ M_ : nat -> prop) :
    @Composition0_def State E M E_ M_.
Proof.
exact (@CompositionRules_proof.Composition0_proof State E M E_ M_).
Qed.
Print Assumptions Composition0.

Theorem GeneralDecomposition0 (E : prop) (E_ Ml_ M_ : nat -> prop) :
    @GeneralDecomposition0_def State E E_ Ml_ M_.
Proof.
exact (@CompositionRules_proof.GeneralDecomposition0_proof State E E_ Ml_ M_).
Qed.
Print Assumptions GeneralDecomposition0.

Corollary GeneralDecomposition1 (dep : nat -> nat -> Prop) (E : prop) (E_ Ml_ M_ : nat -> prop) :
    @GeneralDecomposition1_def State dep E E_ Ml_ M_.
Proof.
exact (@CompositionRules_proof.GeneralDecomposition1_proof State dep E E_ Ml_ M_).
Qed.
Print Assumptions GeneralDecomposition1.

Theorem LocalDecomposition {State2 : Type} (f : State -> State2) (E1 : prop) (E2 : property State2) (F G H : prop) :
    @LocalDecomposition_def State State2 f E1 E2 F G H.
Proof.
exact (@CompositionRules_proof.LocalDecomposition_proof State State2 f E1 E2 F G H).
Qed.
Print Assumptions LocalDecomposition.

Theorem LocalDecomposition0 {State2 : Type} (r : State -> State2 -> Prop) (E1 : prop) (E2 : property State2) (F G H : prop) :
    @LocalDecomposition0_def State State2 r E1 E2 F G H.
Proof.
exact (@CompositionRules_proof.LocalDecomposition0_proof State State2 r E1 E2 F G H).
Qed.
Print Assumptions LocalDecomposition0.

#[local] Example ex_02 {State2 : Type} (f : State -> State2) (F G H : prop) :
    @CompositionRules_def.ex_02_def State State2 f F G H.
Proof.
exact (@CompositionRules_proof.ex_02_proof State State2 f F G H).
Qed.
Print Assumptions ex_02.

End rules.

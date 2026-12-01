(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.examples.proofrules.CompositionRules_def.

#[local] Open Scope tla_scope.

Lemma property_implies_closure_proof {State : Type} (F : property State) :
    @property_implies_closure_def State F.
Proof.
(* TODO *) Admitted.

Lemma machine_closed_def_iff_proof {State : Type} (F L : property State) :
    @machine_closed_def_iff_def State F L.
Proof.
(* TODO *) Admitted.

Section rules.

Context {State : Type}.
#[local] Notation prop := (property State).

Theorem Decomposition0_proof (E Ml M : nat -> prop) :
    @Decomposition0_def State E Ml M.
Proof.
(* TODO *) Admitted.

Example ex_01_proof (Ml0 M0 Ml1 M1 : prop) :
    @CompositionRules_def.ex_01_def State Ml0 M0 Ml1 M1.
Proof.
(* TODO *) Admitted.

Corollary Decomposition1_proof (dep : nat -> nat -> Prop) (E Ml M : nat -> prop) :
    @Decomposition1_def State dep E Ml M.
Proof.
(* TODO *) Admitted.

Corollary Decomposition2_proof {State2 : Type} (r : State -> State2 -> Prop) (E : nat -> property State2) (Ml : nat -> property State) (M : nat -> property State2) :
    @Decomposition2_def State State2 r E Ml M.
Proof.
(* TODO *) Admitted.

Theorem Composition0_proof (E M : prop) (E_ M_ : nat -> prop) :
    @Composition0_def State E M E_ M_.
Proof.
(* TODO *) Admitted.

Theorem GeneralDecomposition0_proof (E : prop) (E_ Ml_ M_ : nat -> prop) :
    @GeneralDecomposition0_def State E E_ Ml_ M_.
Proof.
(* TODO *) Admitted.

Corollary GeneralDecomposition1_proof (dep : nat -> nat -> Prop) (E : prop) (E_ Ml_ M_ : nat -> prop) :
    @GeneralDecomposition1_def State dep E E_ Ml_ M_.
Proof.
(* TODO *) Admitted.

Theorem LocalDecomposition_proof {State2 : Type} (f : State -> State2) (E1 : prop) (E2 : property State2) (F G H : prop) :
    @LocalDecomposition_def State State2 f E1 E2 F G H.
Proof.
(* TODO *) Admitted.

Theorem LocalDecomposition0_proof {State2 : Type} (r : State -> State2 -> Prop) (E1 : prop) (E2 : property State2) (F G H : prop) :
    @LocalDecomposition0_def State State2 r E1 E2 F G H.
Proof.
(* TODO *) Admitted.

Example ex_02_proof {State2 : Type} (f : State -> State2) (F G H : prop) :
    @CompositionRules_def.ex_02_def State State2 f F G H.
Proof.
(* TODO *) Admitted.

End rules.

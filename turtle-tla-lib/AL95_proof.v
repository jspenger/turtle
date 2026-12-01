(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.AL95_def.

#[local] Open Scope tla_scope.

Section al95.

Context {State : Type}.
#[local] Notation prop := (property State).

Theorem Decomposition_proof {V : Type} (v : State -> V) (E Ml M : nat -> prop) :
    @Decomposition_def State V v E Ml M.
Proof.
(* TODO *) Admitted.

Theorem Composition_proof {V : Type} (v : State -> V) (E M : prop) (E_ M_ : nat -> prop) :
    @Composition_def State V v E M E_ M_.
Proof.
(* TODO *) Admitted.

Corollary CompositionCor1_proof {V : Type} (v : State -> V) (E Ml M : prop) :
    @CompositionCor1_def State V v E Ml M.
Proof.
(* TODO *) Admitted.

Theorem GeneralDecomposition_proof {V : Type} (v : State -> V) (E : prop) (E_ Ml_ M_ : nat -> prop) :
    @GeneralDecomposition_def State V v E E_ Ml_ M_.
Proof.
(* TODO *) Admitted.

End al95.

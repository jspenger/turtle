(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

Require Export turtle.tla.lib.AL95_def.
Require turtle.tla.lib.AL95_proof.

Section al95.

Context {State : Type}.
#[local] Notation prop := (property State).

Theorem Decomposition {V : Type} (v : State -> V) (E Ml M : nat -> prop) :
    @Decomposition_def State V v E Ml M.
Proof.
exact (@AL95_proof.Decomposition_proof State V v E Ml M).
Qed.
Print Assumptions Decomposition.

Theorem Composition {V : Type} (v : State -> V) (E M : prop) (E_ M_ : nat -> prop) :
    @Composition_def State V v E M E_ M_.
Proof.
exact (@AL95_proof.Composition_proof State V v E M E_ M_).
Qed.
Print Assumptions Composition.

Corollary CompositionCor1 {V : Type} (v : State -> V) (E Ml M : prop) :
    @CompositionCor1_def State V v E Ml M.
Proof.
exact (@AL95_proof.CompositionCor1_proof State V v E Ml M).
Qed.
Print Assumptions CompositionCor1.

Theorem GeneralDecomposition {V : Type} (v : State -> V) (E : prop) (E_ Ml_ M_ : nat -> prop) :
    @GeneralDecomposition_def State V v E E_ Ml_ M_.
Proof.
exact (@AL95_proof.GeneralDecomposition_proof State V v E E_ Ml_ M_).
Qed.
Print Assumptions GeneralDecomposition.

End al95.

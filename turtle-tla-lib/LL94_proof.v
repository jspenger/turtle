(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.LL94_def.

#[local] Open Scope tla_scope.

Section ll94.

Context {State : Type}.
#[local] Notation prop := (property State).

Lemma STL1_proof (F : prop) :
    @STL1_def State F.
Proof.
(* TODO *) Admitted.

Lemma STL2_proof (F : prop) :
    @STL2_def State F.
Proof.
(* TODO *) Admitted.

Lemma STL3_proof (F : prop) :
    @STL3_def State F.
Proof.
(* TODO *) Admitted.

Lemma STL4_proof (F G : prop) :
    @STL4_def State F G.
Proof.
(* TODO *) Admitted.

Lemma STL5_proof (F G : prop) :
    @STL5_def State F G.
Proof.
(* TODO *) Admitted.

Lemma STL6_proof (F G : prop) :
    @STL6_def State F G.
Proof.
(* TODO *) Admitted.

Lemma LATTICE_proof (T : Type) (wf_rel : T -> T -> Prop) (F : prop) (H : T -> prop) (G : prop) :
    @LATTICE_def State T wf_rel F H G.
Proof.
(* TODO *) Admitted.

Lemma STL4_2_proof (F G : prop) :
    @STL4_2_def State F G.
Proof.
(* TODO *) Admitted.

Lemma _R1_proof (F G : prop) :
    @_R1_def State F G.
Proof.
(* TODO *) Admitted.

Lemma _R2_proof (F G : prop) :
    @_R2_def State F G.
Proof.
(* TODO *) Admitted.

Lemma TLA1_proof {V : Type} (P : prop) (f : State -> V) :
    @TLA1_def State V P f.
Proof.
(* TODO *) Admitted.

Lemma TLA2_proof {Vf Vg : Type} (P A Q B : prop) (f : State -> Vf) (g : State -> Vg) :
    @TLA2_def State Vf Vg P A Q B f g.
Proof.
(* TODO *) Admitted.

Lemma INV1_proof {V : Type} (I N : prop) (f : State -> V) :
    @INV1_def State V I N f.
Proof.
(* TODO *) Admitted.

Lemma INV2_proof {V : Type} (I N : prop) (f : State -> V) :
    @INV2_def State V I N f.
Proof.
(* TODO *) Admitted.

Lemma F1_proof {T : Type} (F : T -> prop) (e : T) :
    @F1_def State T F e.
Proof.
(* TODO *) Admitted.

Lemma F2_proof {T : Type} (F : T -> prop) (G : prop) :
    @F2_def State T F G.
Proof.
(* TODO *) Admitted.

End ll94.

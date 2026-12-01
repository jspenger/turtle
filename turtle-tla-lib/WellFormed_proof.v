(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.WellFormed_def.

#[local] Open Scope tla_scope.

Section rules.

Context {State : Type}.
#[local] Notation prop := (property State).

Theorem wellformed_stuttering_closed_proof (F : prop) :
    @wellformed_stuttering_closed_def State F.
Proof.
(* TODO *) Admitted.

Theorem kanonical_wellformed_proof (F : prop) :
    @kanonical_wellformed_def State F.
Proof.
(* TODO *) Admitted.

Corollary kanonical_stuttering_closed_proof (F : prop) :
    @kanonical_stuttering_closed_def State F.
Proof.
(* TODO *) Admitted.

End rules.

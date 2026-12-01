(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

Require Export turtle.tla.lib.WellFormed_def.
Require turtle.tla.lib.WellFormed_proof.

Section rules.

Context {State : Type}.
#[local] Notation prop := (property State).

Theorem wellformed_stuttering_closed (F : prop) :
    @wellformed_stuttering_closed_def State F.
Proof.
exact (@WellFormed_proof.wellformed_stuttering_closed_proof State F).
Qed.
Print Assumptions wellformed_stuttering_closed.

Theorem kanonical_wellformed (F : prop) :
    @kanonical_wellformed_def State F.
Proof.
exact (@WellFormed_proof.kanonical_wellformed_proof State F).
Qed.
Print Assumptions kanonical_wellformed.

Corollary kanonical_stuttering_closed (F : prop) :
    @kanonical_stuttering_closed_def State F.
Proof.
exact (@WellFormed_proof.kanonical_stuttering_closed_proof State F).
Qed.
Print Assumptions kanonical_stuttering_closed.

End rules.

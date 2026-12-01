(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.Common_def.

#[local] Open Scope tla_scope.

Section common.

Context {State : Type}.
#[local] Notation prop := (property State).

Lemma util_suffix_0_proof (beh : behavior State) :
    @util_suffix_0_def State beh.
Proof.
(* TODO *) Admitted.

Lemma util_beh_eq_proof (b c : behavior State) :
    @util_beh_eq_def State b c.
Proof.
(* TODO *) Admitted.

End common.

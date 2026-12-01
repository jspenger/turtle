(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

Require Export turtle.tla.lib.Common_def.
Require turtle.tla.lib.Common_proof.

Section common.

Context {State : Type}.
#[local] Notation prop := (property State).

Lemma util_suffix_0 (beh : behavior State) :
    @util_suffix_0_def State beh.
Proof.
exact (@Common_proof.util_suffix_0_proof State beh).
Qed.
Print Assumptions util_suffix_0.

Lemma util_beh_eq (b c : behavior State) :
    @util_beh_eq_def State b c.
Proof.
exact (@Common_proof.util_beh_eq_proof State b c).
Qed.
Print Assumptions util_beh_eq.

End common.

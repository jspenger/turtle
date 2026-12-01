(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

#[local] Open Scope tla_scope.

Section common.

Context {State : Type}.
#[local] Notation prop := (property State).

Definition util_suffix_0_def (beh : behavior State) : Prop :=
    util_suffix beh 0 = beh.

Definition util_beh_eq_def (b c : behavior State) : Prop :=
    (forall n : nat, b n = c n) ->
        util_stuttering_equivalent b c.

End common.

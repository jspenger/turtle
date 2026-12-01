(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.examples.hourclock.HourClock_def.

#[local] Open Scope tla_scope.

Theorem hc_impl_type_ok_proof :
    hc_impl_type_ok_def.
Proof.
    (* The proof is left as an exercise for the reader ;-) *)
(* TODO *) Admitted.

Theorem hc_impl_incr_ok_proof :
    hc_impl_incr_ok_def.
Proof.
(* TODO *) Admitted.

Theorem safety_impl_hc_proof :
    safety_impl_hc_def.
Proof.
(* TODO *) Admitted.

Theorem not_hc_impl_live_proof :
    not_hc_impl_live_def.
Proof.
(* TODO *) Admitted.

Theorem fair_hc_impl_live_proof :
    fair_hc_impl_live_def.
Proof.
(* TODO *) Admitted.

Theorem hmc_refines_hc_proof :
    hmc_refines_hc_def.
Proof.
(* TODO *) Admitted.

Theorem hc_refines_hmc_proof :
    hc_refines_hmc_def.
Proof.
(* TODO *) Admitted.

Theorem hmc_equiv_hc_proof :
    hmc_equiv_hc_def.
Proof.
(* TODO *) Admitted.

Theorem fair_hmc_refines_fair_hc_proof :
    fair_hmc_refines_fair_hc_def.
Proof.
(* TODO *) Admitted.

Theorem fair_hc_refines_fair_hmc_proof :
    fair_hc_refines_fair_hmc_def.
Proof.
(* TODO *) Admitted.

Theorem fair_hmc_equiv_fair_hc_proof :
    fair_hmc_equiv_fair_hc_def.
Proof.
(* TODO *) Admitted.

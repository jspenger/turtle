(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Export turtle.examples.hourclock.HourClock_def.
Require turtle.examples.hourclock.HourClock_proof.

Theorem hc_impl_type_ok :
    hc_impl_type_ok_def.
Proof.
exact @HourClock_proof.hc_impl_type_ok_proof.
Qed.
Print Assumptions hc_impl_type_ok.

Theorem hc_impl_incr_ok :
    hc_impl_incr_ok_def.
Proof.
exact @HourClock_proof.hc_impl_incr_ok_proof.
Qed.
Print Assumptions hc_impl_incr_ok.

Theorem safety_impl_hc :
    safety_impl_hc_def.
Proof.
exact @HourClock_proof.safety_impl_hc_proof.
Qed.
Print Assumptions safety_impl_hc.

Theorem not_hc_impl_live :
    not_hc_impl_live_def.
Proof.
exact @HourClock_proof.not_hc_impl_live_proof.
Qed.
Print Assumptions not_hc_impl_live.

Theorem fair_hc_impl_live :
    fair_hc_impl_live_def.
Proof.
exact @HourClock_proof.fair_hc_impl_live_proof.
Qed.
Print Assumptions fair_hc_impl_live.

Theorem hmc_refines_hc :
    hmc_refines_hc_def.
Proof.
exact @HourClock_proof.hmc_refines_hc_proof.
Qed.
Print Assumptions hmc_refines_hc.

Theorem hc_refines_hmc :
    hc_refines_hmc_def.
Proof.
exact @HourClock_proof.hc_refines_hmc_proof.
Qed.
Print Assumptions hc_refines_hmc.

Theorem hmc_equiv_hc :
    hmc_equiv_hc_def.
Proof.
exact @HourClock_proof.hmc_equiv_hc_proof.
Qed.
Print Assumptions hmc_equiv_hc.

Theorem fair_hmc_refines_fair_hc :
    fair_hmc_refines_fair_hc_def.
Proof.
exact @HourClock_proof.fair_hmc_refines_fair_hc_proof.
Qed.
Print Assumptions fair_hmc_refines_fair_hc.

Theorem fair_hc_refines_fair_hmc :
    fair_hc_refines_fair_hmc_def.
Proof.
exact @HourClock_proof.fair_hc_refines_fair_hmc_proof.
Qed.
Print Assumptions fair_hc_refines_fair_hmc.

Theorem fair_hmc_equiv_fair_hc :
    fair_hmc_equiv_fair_hc_def.
Proof.
exact @HourClock_proof.fair_hmc_equiv_fair_hc_proof.
Qed.
Print Assumptions fair_hmc_equiv_fair_hc.

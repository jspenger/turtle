(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.Map_def.

#[local] Open Scope tla_scope.

Section map.

Context {St1 St2 : Type}.
#[local] Notation prop1 := (property St1).
#[local] Notation prop2 := (property St2).

Theorem map_adj_pre_univ_map_proof (f : St1 -> St2) (F : prop1) (G : prop2) :
    @map_adj_pre_univ_map_def St1 St2 f F G.
Proof.
(* TODO *) Admitted.

Theorem pre_map_adj_univ_map_proof (f : St1 -> St2) (F : prop1) (G : prop2) :
    @pre_map_adj_univ_map_def St1 St2 f F G.
Proof.
(* TODO *) Admitted.

Theorem rel_map_adj_pre_univ_rel_map_proof (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    @rel_map_adj_pre_univ_rel_map_def St1 St2 r F G.
Proof.
(* TODO *) Admitted.

Theorem pre_rel_map_adj_univ_rel_map_proof (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    @pre_rel_map_adj_univ_rel_map_def St1 St2 r F G.
Proof.
(* TODO *) Admitted.

Theorem subst_equiv_pre_map_proof (f : St1 -> St2) (G : prop2) :
    @subst_equiv_pre_map_def St1 St2 f G.
Proof.
(* TODO *) Admitted.

Theorem subst_equiv_pre_univ_map_proof (f : St1 -> St2) (G : prop2) :
    @subst_equiv_pre_univ_map_def St1 St2 f G.
Proof.
(* TODO *) Admitted.

Theorem pre_map_equiv_pre_univ_map_proof (f : St1 -> St2) (G : prop2) :
    @pre_map_equiv_pre_univ_map_def St1 St2 f G.
Proof.
(* TODO *) Admitted.

Theorem rel_map_impl_pre_map_proof (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @rel_map_impl_pre_map_def St1 St2 r e F.
Proof.
(* TODO *) Admitted.

Theorem pre_univ_map_impl_univ_rel_map_proof (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @pre_univ_map_impl_univ_rel_map_def St1 St2 r e F.
Proof.
(* TODO *) Admitted.

Theorem pre_rel_map_impl_pre_map_proof (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @pre_rel_map_impl_pre_map_def St1 St2 r f G.
Proof.
(* TODO *) Admitted.

Theorem pre_univ_map_impl_pre_univ_rel_map_proof (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @pre_univ_map_impl_pre_univ_rel_map_def St1 St2 r f G.
Proof.
(* TODO *) Admitted.

Theorem map_and_pre_map_proof (f : St1 -> St2) (F : prop1) (G : prop2) :
    @map_and_pre_map_def St1 St2 f F G.
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_pre_rel_map_proof (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    @rel_map_and_pre_rel_map_def St1 St2 r F G.
Proof.
(* TODO *) Admitted.

End map.

Section map_2.

Context {St1 St2 : Type}.
#[local] Notation prop1 := (property St1).
#[local] Notation prop2 := (property St2).

Corollary rel_map_impl_subst_proof (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @rel_map_impl_subst_def St1 St2 r e F.
Proof.
(* TODO *) Admitted.

Corollary rel_map_impl_subst_proj_fst_proof (F : prop1) :
    @rel_map_impl_subst_proj_fst_def St1 St2 F.
Proof.
(* TODO *) Admitted.

Corollary rel_map_impl_subst_proj_snd_proof (G : prop2) :
    @rel_map_impl_subst_proj_snd_def St1 St2 G.
Proof.
(* TODO *) Admitted.

Corollary subst_impl_univ_rel_map_proof (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @subst_impl_univ_rel_map_def St1 St2 r e F.
Proof.
(* TODO *) Admitted.

Corollary pre_rel_map_impl_subst_proof (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @pre_rel_map_impl_subst_def St1 St2 r f G.
Proof.
(* TODO *) Admitted.

Corollary subst_impl_pre_univ_rel_map_proof (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @subst_impl_pre_univ_rel_map_def St1 St2 r f G.
Proof.
(* TODO *) Admitted.

Theorem map_and_distr_proof (f : St1 -> St2) (F G : prop1) :
    @map_and_distr_def St1 St2 f F G.
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_distr_proof (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_and_distr_def St1 St2 r F G.
Proof.
(* TODO *) Admitted.

Theorem map_and_distr_r_proof (f : St1 -> St2) (F G : prop1) :
    @map_and_distr_r_def St1 St2 f F G.
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_distr_r_proof (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_and_distr_r_def St1 St2 r F G.
Proof.
(* TODO *) Admitted.

Theorem map_and_distr_indep_proof (f : St1 -> St2) (F G : prop1) :
    @map_and_distr_indep_def St1 St2 f F G.
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_distr_indep_proof (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_and_distr_indep_def St1 St2 r F G.
Proof.
(* TODO *) Admitted.

Theorem map_impl_proof (f : St1 -> St2) (F G : prop1) :
    @map_impl_def St1 St2 f F G.
Proof.
(* TODO *) Admitted.

Theorem rel_map_impl_proof (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_impl_def St1 St2 r F G.
Proof.
(* TODO *) Admitted.

End map_2.

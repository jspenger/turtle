(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

Require Export turtle.tla.lib.Map_def.
Require turtle.tla.lib.Map_proof.

Section map.

Context {St1 St2 : Type}.
#[local] Notation prop1 := (property St1).
#[local] Notation prop2 := (property St2).

Theorem map_adj_pre_univ_map (f : St1 -> St2) (F : prop1) (G : prop2) :
    @map_adj_pre_univ_map_def St1 St2 f F G.
Proof.
exact (@Map_proof.map_adj_pre_univ_map_proof St1 St2 f F G).
Qed.
Print Assumptions map_adj_pre_univ_map.

Theorem pre_map_adj_univ_map (f : St1 -> St2) (F : prop1) (G : prop2) :
    @pre_map_adj_univ_map_def St1 St2 f F G.
Proof.
exact (@Map_proof.pre_map_adj_univ_map_proof St1 St2 f F G).
Qed.
Print Assumptions pre_map_adj_univ_map.

Theorem rel_map_adj_pre_univ_rel_map (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    @rel_map_adj_pre_univ_rel_map_def St1 St2 r F G.
Proof.
exact (@Map_proof.rel_map_adj_pre_univ_rel_map_proof St1 St2 r F G).
Qed.
Print Assumptions rel_map_adj_pre_univ_rel_map.

Theorem pre_rel_map_adj_univ_rel_map (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    @pre_rel_map_adj_univ_rel_map_def St1 St2 r F G.
Proof.
exact (@Map_proof.pre_rel_map_adj_univ_rel_map_proof St1 St2 r F G).
Qed.
Print Assumptions pre_rel_map_adj_univ_rel_map.

Theorem subst_equiv_pre_map (f : St1 -> St2) (G : prop2) :
    @subst_equiv_pre_map_def St1 St2 f G.
Proof.
exact (@Map_proof.subst_equiv_pre_map_proof St1 St2 f G).
Qed.
Print Assumptions subst_equiv_pre_map.

Theorem subst_equiv_pre_univ_map (f : St1 -> St2) (G : prop2) :
    @subst_equiv_pre_univ_map_def St1 St2 f G.
Proof.
exact (@Map_proof.subst_equiv_pre_univ_map_proof St1 St2 f G).
Qed.
Print Assumptions subst_equiv_pre_univ_map.

Theorem pre_map_equiv_pre_univ_map (f : St1 -> St2) (G : prop2) :
    @pre_map_equiv_pre_univ_map_def St1 St2 f G.
Proof.
exact (@Map_proof.pre_map_equiv_pre_univ_map_proof St1 St2 f G).
Qed.
Print Assumptions pre_map_equiv_pre_univ_map.

Theorem rel_map_impl_pre_map (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @rel_map_impl_pre_map_def St1 St2 r e F.
Proof.
exact (@Map_proof.rel_map_impl_pre_map_proof St1 St2 r e F).
Qed.
Print Assumptions rel_map_impl_pre_map.

Theorem pre_univ_map_impl_univ_rel_map (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @pre_univ_map_impl_univ_rel_map_def St1 St2 r e F.
Proof.
exact (@Map_proof.pre_univ_map_impl_univ_rel_map_proof St1 St2 r e F).
Qed.
Print Assumptions pre_univ_map_impl_univ_rel_map.

Theorem pre_rel_map_impl_pre_map (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @pre_rel_map_impl_pre_map_def St1 St2 r f G.
Proof.
exact (@Map_proof.pre_rel_map_impl_pre_map_proof St1 St2 r f G).
Qed.
Print Assumptions pre_rel_map_impl_pre_map.

Theorem pre_univ_map_impl_pre_univ_rel_map (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @pre_univ_map_impl_pre_univ_rel_map_def St1 St2 r f G.
Proof.
exact (@Map_proof.pre_univ_map_impl_pre_univ_rel_map_proof St1 St2 r f G).
Qed.
Print Assumptions pre_univ_map_impl_pre_univ_rel_map.

Theorem map_and_pre_map (f : St1 -> St2) (F : prop1) (G : prop2) :
    @map_and_pre_map_def St1 St2 f F G.
Proof.
exact (@Map_proof.map_and_pre_map_proof St1 St2 f F G).
Qed.
Print Assumptions map_and_pre_map.

Theorem rel_map_and_pre_rel_map (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    @rel_map_and_pre_rel_map_def St1 St2 r F G.
Proof.
exact (@Map_proof.rel_map_and_pre_rel_map_proof St1 St2 r F G).
Qed.
Print Assumptions rel_map_and_pre_rel_map.

End map.

Section map_2.

Context {St1 St2 : Type}.
#[local] Notation prop1 := (property St1).
#[local] Notation prop2 := (property St2).

Corollary rel_map_impl_subst (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @rel_map_impl_subst_def St1 St2 r e F.
Proof.
exact (@Map_proof.rel_map_impl_subst_proof St1 St2 r e F).
Qed.
Print Assumptions rel_map_impl_subst.

Corollary rel_map_impl_subst_proj_fst (F : prop1) :
    @rel_map_impl_subst_proj_fst_def St1 St2 F.
Proof.
exact (@Map_proof.rel_map_impl_subst_proj_fst_proof St1 St2 F).
Qed.
Print Assumptions rel_map_impl_subst_proj_fst.

Corollary rel_map_impl_subst_proj_snd (G : prop2) :
    @rel_map_impl_subst_proj_snd_def St1 St2 G.
Proof.
exact (@Map_proof.rel_map_impl_subst_proj_snd_proof St1 St2 G).
Qed.
Print Assumptions rel_map_impl_subst_proj_snd.

Corollary subst_impl_univ_rel_map (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    @subst_impl_univ_rel_map_def St1 St2 r e F.
Proof.
exact (@Map_proof.subst_impl_univ_rel_map_proof St1 St2 r e F).
Qed.
Print Assumptions subst_impl_univ_rel_map.

Corollary pre_rel_map_impl_subst (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @pre_rel_map_impl_subst_def St1 St2 r f G.
Proof.
exact (@Map_proof.pre_rel_map_impl_subst_proof St1 St2 r f G).
Qed.
Print Assumptions pre_rel_map_impl_subst.

Corollary subst_impl_pre_univ_rel_map (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    @subst_impl_pre_univ_rel_map_def St1 St2 r f G.
Proof.
exact (@Map_proof.subst_impl_pre_univ_rel_map_proof St1 St2 r f G).
Qed.
Print Assumptions subst_impl_pre_univ_rel_map.

Theorem map_and_distr (f : St1 -> St2) (F G : prop1) :
    @map_and_distr_def St1 St2 f F G.
Proof.
exact (@Map_proof.map_and_distr_proof St1 St2 f F G).
Qed.
Print Assumptions map_and_distr.

Theorem rel_map_and_distr (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_and_distr_def St1 St2 r F G.
Proof.
exact (@Map_proof.rel_map_and_distr_proof St1 St2 r F G).
Qed.
Print Assumptions rel_map_and_distr.

Theorem map_and_distr_r (f : St1 -> St2) (F G : prop1) :
    @map_and_distr_r_def St1 St2 f F G.
Proof.
exact (@Map_proof.map_and_distr_r_proof St1 St2 f F G).
Qed.
Print Assumptions map_and_distr_r.

Theorem rel_map_and_distr_r (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_and_distr_r_def St1 St2 r F G.
Proof.
exact (@Map_proof.rel_map_and_distr_r_proof St1 St2 r F G).
Qed.
Print Assumptions rel_map_and_distr_r.

Theorem map_and_distr_indep (f : St1 -> St2) (F G : prop1) :
    @map_and_distr_indep_def St1 St2 f F G.
Proof.
exact (@Map_proof.map_and_distr_indep_proof St1 St2 f F G).
Qed.
Print Assumptions map_and_distr_indep.

Theorem rel_map_and_distr_indep (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_and_distr_indep_def St1 St2 r F G.
Proof.
exact (@Map_proof.rel_map_and_distr_indep_proof St1 St2 r F G).
Qed.
Print Assumptions rel_map_and_distr_indep.

Theorem map_impl (f : St1 -> St2) (F G : prop1) :
    @map_impl_def St1 St2 f F G.
Proof.
exact (@Map_proof.map_impl_proof St1 St2 f F G).
Qed.
Print Assumptions map_impl.

Theorem rel_map_impl (r : St1 -> St2 -> Prop) (F G : prop1) :
    @rel_map_impl_def St1 St2 r F G.
Proof.
exact (@Map_proof.rel_map_impl_proof St1 St2 r F G).
Qed.
Print Assumptions rel_map_impl.

End map_2.

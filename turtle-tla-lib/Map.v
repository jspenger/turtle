(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.TLA_2.

#[local] Open Scope tla_scope.

Section map.

Context {St1 St2 : Type}.
#[local] Notation prop1 := (property St1).
#[local] Notation prop2 := (property St2).

(* Adjoint rules *)

Theorem map_adj_pre_univ_map (f : St1 -> St2) (F : prop1) (G : prop2) :
    valid ((\map f F) \impl G)
    <->
    valid (F          \impl (\pre_univ_map f G)).
Proof.
(* TODO *) Admitted.

Theorem pre_map_adj_univ_map (f : St1 -> St2) (F : prop1) (G : prop2) :
    valid ((\pre_map f G) \impl F)
    <->
    valid (G              \impl (\univ_map f F)).
Proof.
(* TODO *) Admitted.

Theorem rel_map_adj_pre_univ_rel_map (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    valid ((\rel_map r F) \impl G)
    <->
    valid (F              \impl (\pre_univ_rel_map r G)).
Proof.
(* TODO *) Admitted.

Theorem pre_rel_map_adj_univ_rel_map (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    valid ((\pre_rel_map r G) \impl F)
    <->
    valid (G                  \impl (\univ_rel_map r F)).
Proof.
(* TODO *) Admitted.

(* Elim via subst *)

Theorem subst_equiv_pre_map (f : St1 -> St2) (G : prop2) :
    util_stuttering_closed G
    ->
    valid (
        (\subst f G)
        \equiv
        (\pre_map f G)).
Proof.
(* TODO *) Admitted.

Theorem subst_equiv_pre_univ_map (f : St1 -> St2) (G : prop2) :
    util_stuttering_closed G
    ->
    valid (
        (\subst f G)
        \equiv
        (\pre_univ_map f G)).
Proof.
(* TODO *) Admitted.

Theorem pre_map_equiv_pre_univ_map (f : St1 -> St2) (G : prop2) :
    util_stuttering_closed G
    ->
    valid (
        (\pre_map f G)
        \equiv
        (\pre_univ_map f G)).
Proof.
(* TODO *) Admitted.

Theorem rel_map_impl_pre_map (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    (forall s1 s2, r s1 s2 -> s1 = e s2)
    ->
    valid (
        (\rel_map r F)
        \impl
        (\pre_map e F)).
Proof.
(* TODO *) Admitted.

Theorem pre_univ_map_impl_univ_rel_map (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    (forall s1 s2, r s1 s2 -> s1 = e s2)
    ->
    valid (
        (\pre_univ_map e F)
        \impl
        (\univ_rel_map r F)).
Proof.
(* TODO *) Admitted.

Theorem pre_rel_map_impl_pre_map (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    (forall s1 s2, r s1 s2 -> (f s1) = s2)
    ->
    valid (
        (\pre_rel_map r G)
        \impl
        (\pre_map f G)).
Proof.
(* TODO *) Admitted.

Theorem pre_univ_map_impl_pre_univ_rel_map (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    (forall s1 s2, r s1 s2 -> (f s1) = s2)
    ->
    valid (
        (\pre_univ_map f G)
        \impl
        (\pre_univ_rel_map r G)).
Proof.
(* TODO *) Admitted.

(* TODO: Find name... *)

Theorem map_and_pre_map (f : St1 -> St2) (F : prop1) (G : prop2) :
    valid (
        ((\map f F) \land G)
        \impl
        (\map f (F \land (\pre_map f G)))).
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_pre_rel_map (r : St1 -> St2 -> Prop) (F : prop1) (G : prop2) :
    valid (
        ((\rel_map r F) \land G)
        \impl
        (\rel_map r (F \land (\pre_rel_map r G)))).
Proof.
(* TODO *) Admitted.

End map.

(* Derived: ... *)

(* Indepdendent context to `Section map` *)

Section map_2.

Context {St1 St2 : Type}.
#[local] Notation prop1 := (property St1).
#[local] Notation prop2 := (property St2).

(* Elim via subst *)

Corollary rel_map_impl_subst (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    util_stuttering_closed F
    ->
    (forall s1 s2, r s1 s2 -> s1 = e s2)
    ->
    valid (
        (\rel_map r F)
        \impl
        (\subst e F)).
Proof.
(* TODO *) Admitted.

Corollary rel_map_impl_subst_proj_fst (F : prop1) :
    util_stuttering_closed F
    ->
    valid (
        (\rel_map (fun s1 (s2 : St1 * St2) => s1 = fst s2) F)
        \impl
        (\subst fst F)).
Proof.
(* TODO *) Admitted.

Corollary rel_map_impl_subst_proj_snd (G : prop2) :
    util_stuttering_closed G
    ->
    valid (
        (\rel_map (fun s1 (s2 : St1 * St2) => s1 = snd s2) G)
        \impl
        (\subst snd G)).
Proof.
(* TODO *) Admitted.

Corollary subst_impl_univ_rel_map (r : St1 -> St2 -> Prop) (e : St2 -> St1) (F : prop1) :
    util_stuttering_closed F
    ->
    (forall s1 s2, r s1 s2 -> s1 = e s2)
    ->
    valid (
        (\subst e F)
        \impl
        (\univ_rel_map r F)).
Proof.
(* TODO *) Admitted.

Corollary pre_rel_map_impl_subst (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    (forall s1 s2, r s1 s2 -> (f s1) = s2)
    ->
    util_stuttering_closed G
    ->
    valid (
        (\pre_rel_map r G)
        \impl
        (\subst f G)).
Proof.
(* TODO *) Admitted.

Corollary subst_impl_pre_univ_rel_map (r : St1 -> St2 -> Prop) (f : St1 -> St2) (G : prop2) :
    (forall s1 s2, r s1 s2 -> (f s1) = s2)
    ->
    util_stuttering_closed G
    ->
    valid (
        (\subst f G)
        \impl
        (\pre_univ_rel_map r G)).
Proof.
(* TODO *) Admitted.

(* Distributivity *)

Theorem map_and_distr (f : St1 -> St2) (F G : prop1) :
    valid (
        (\map f (F \land G))
        \impl  (* c.f. \equiv in [map_and_distr_indep] *)
        ((\map f F) \land (\map f G))).
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_distr (r : St1 -> St2 -> Prop) (F G : prop1) :
    valid (
        (\rel_map r (F \land G))
        \impl
        ((\rel_map r F) \land (\rel_map r G))).
Proof.
(* TODO *) Admitted.

(* Distributivity with indep hypothesis *)

Theorem map_and_distr_r (f : St1 -> St2) (F G : prop1) :
    valid (
        ((\map f F) \land (\univ_map f G))
        \impl
        (\map f (F \land G))).
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_distr_r (r : St1 -> St2 -> Prop) (F G : prop1) :
    valid (
        ((\rel_map r F) \land (\univ_rel_map r G))
        \impl
        (\rel_map r (F \land G))).
Proof.
(* TODO *) Admitted.

Theorem map_and_distr_indep (f : St1 -> St2) (F G : prop1) :
    valid (
        (\map f G)
        \impl
        (\univ_map f G))
    ->
    valid (
        (\map f (F \land G))
        \equiv  (* c.f. \impl in [map_and_distr] *)
        (
            (\map f F)
            \land
            (\map f G))).
Proof.
(* TODO *) Admitted.

Theorem rel_map_and_distr_indep (r : St1 -> St2 -> Prop) (F G : prop1) :
    valid (
        (\rel_map r G)
        \impl
        (\univ_rel_map r G))
    ->
    valid (
        (\rel_map r (F \land G))
        \equiv  (* c.f. \impl in [rel_map_and_distr] *)
        (
            (\rel_map r F)
            \land
            (\rel_map r G))).
Proof.
(* TODO *) Admitted.

(* Name... *)

Theorem map_impl (f : St1 -> St2) (F G : prop1) :
    valid (F \impl G)
    ->
    valid ((\map f F) \impl (\map f G)).
Proof.
(* TODO *) Admitted.

Theorem rel_map_impl (r : St1 -> St2 -> Prop) (F G : prop1) :
    valid (F \impl G)
    ->
    valid ((\rel_map r F) \impl (\rel_map r G)).
Proof.
(* TODO *) Admitted.

End map_2.

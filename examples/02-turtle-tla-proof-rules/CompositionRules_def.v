(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import turtle.tla.TLA.
Require Import turtle.tla.TLA_2.

#[local] Open Scope tla_scope.

(* ========================================================================== *)
(* The proof rules are from (unless otherwise stated):                        *)
(* > Leslie Lamport. 2026. A Science of Concurrent Programs. Cambridge        *)
(* > University Press.                                                        *)
(* > https://doi.org/10.1017/9781009719841                                    *)
(*                                                                            *)
(* Other references:                                                          *)
(* > Martin Abadi and Leslie Lamport. 1995. Conjoining Specifications. ACM    *)
(* > Trans. Program. Lang. Syst. 17, 3 (May 1995), 507-535.                   *)
(* > https://doi.org/10.1145/203095.201069                                    *)
(* ========================================================================== *)

(* ========================================================================== *)
(* Utility lemmas                                                             *)
(* ========================================================================== *)

Definition property_implies_closure_def {State : Type} (F : property State) : Prop :=
    valid (F \impl util_closure F).

Definition machine_closed_def_iff_def {State : Type} (F L : property State) : Prop :=
    util_machine_closed F L <->
        (* Ref: SCP Section 4.2.2 *)
        (* "In general, a pair <S, L>, where S is a safety property and L a
           liveness property, is defined to be machine closed iff every finite
           behavior satisfying S can be completed to a behavior satisfying
           S /\ L." *)
        util_prop_is_safety F
        /\ (forall (beh : behavior State) (n: nat),
                (* The definition of `util_tts` states that some behavior
                   with prefix `beh` up to state `n` satisfies `F` *)
                (util_tts F beh n) ->
                    (util_tts (F \land L) beh n)).

(* ========================================================================== *)
(* Composition                                                                *)
(* ========================================================================== *)

Section rules.

Context {State : Type}.
#[local] Notation prop := (property State).

(* Not from refs *)
(* Acyclic form of the `Decomposition` theorem with strengthening of hypothesis 
   (1.) by replacing `util_closure (M j)` with `M j` *)
Definition Decomposition0_def (E Ml M : nat -> prop) : Prop :=
    (* If... *)
    (* 1. *)
    (forall i : nat,
            valid ((\A j \st ((\lift0 (j < i)) \impl (M j)))
                \impl (E i))) ->
    (* 2. (b) *)
    (forall i : nat,
            valid (((E i) \land ((Ml i) \land (\A j \st ((\lift0 (j < i)) \impl (M j)))))
                \impl (M i))) ->
    (* ...then *)
    valid ((\A i \st Ml i) \impl (\A i \st M i)).

(* Acyclic composition of `M0` and `M1` where `M1` depends on the specification 
   of `M0` (and not the implementation `Ml0` of `M0`). *)
(* Not from refs *)
#[local] Definition ex_01_def (Ml0 M0 Ml1 M1 : prop) : Prop :=
    valid (Ml0  \impl  M0)  ->
        valid ((M0 \land Ml1)  \impl  M1)  ->
            valid ((Ml0 \land Ml1)  \impl  (M0 \land M1)).

(* Not from refs *)
(* Acyclic form of the `Decomposition` theorem with structure defined over
   `dep`endency relation (`dep i j` reads "j depends on i" or "i before j")
   (cf. Decomposition0). *)
Definition Decomposition1_def (dep : nat -> nat -> Prop) (E Ml M : nat -> prop) : Prop :=
    well_founded dep -> (* The `dep` relation is acyclic and well-founded *)
    (* If... *)
    (* 1. *)
    (forall i : nat,
            valid ((\A j \st ((\lift0 (dep j i)) \impl (M j)))
                \impl (E i))) ->
    (* 2. (b) *)
    (forall i : nat,
            valid (((E i) \land ((Ml i) \land (\A j \st ((\lift0 (dep j i)) \impl (M j)))))
                \impl (M i))) ->
    (* ...then *)
    valid ((\A i \st Ml i) \impl (\A i \st M i)).

(* Not from refs *)
(* Refinement form of the `Decomposition` theorem (cf.
   Decomposition1). *)
Definition Decomposition2_def {State2 : Type} (r : State -> State2 -> Prop) (E : nat -> property State2) (Ml : nat -> property State) (M : nat -> property State2) : Prop :=
    (* If... *)
    (* 1. *)
    (forall i : nat,
            valid ((\A j \st ((\lift0 (j < i)) \impl (M j)))
                \impl (E i))) ->
    (* 2. (b) *)
    (forall i : nat,
            valid (((E i) \land ((\rel_map r (Ml i)) \land (\A j \st ((\lift0 (j < i)) \impl (M j)))))
                \impl (M i))) ->
    (* ...then *)
    valid ((\rel_map r (\A i \st Ml i)) \impl (\A i \st M i)).

(* Not from refs *)
(* Acyclic form of the `Composition` theorem with strengthening of hypothesis
   (1.) by replacing `util_closure E` with `E` and `util_closure (M_ j)` with
   `M_ j` *)
Definition Composition0_def (E M : prop) (E_ M_ : nat -> prop) : Prop :=
    (* If... *)
    (* 1. *)
    valid (\A i \st ((E \land (\A j \st ((\lift0 (j < i)) \impl (M_ j))))
        \impl (E_ i))) ->
    (* 2. (b) *)
    valid ((E \land (\A j \st M_ j))
        \impl M) ->
    (* ...then *)
    valid ((\A j \st ((E_ j) \impl (M_ j)))
        \impl (E \impl M)).

(* Not from refs *)
(* Acyclic form of the `GeneralDecomposition` theorem with strengthening of
   hypothesis (1) by replacing `util_closure E` with `E` and
   `util_closure (M j)` with `M j` *)
Definition GeneralDecomposition0_def (E : prop) (E_ Ml_ M_ : nat -> prop) : Prop :=
    (* If... *)
    (* (1) *)
    (forall i : nat,
            valid ((E \land (\A j \st ((\lift0 (j < i)) \impl (M_ j))))
                \impl (E_ i))) ->
    (* (2) (b) *)
    (forall i : nat,
            valid (((E_ i) \land ((Ml_ i) \land (\A j \st ((\lift0 (j < i)) \impl (M_ j)))))
                \impl (M_ i))) ->
    (* ...then *)
    (* (b) *)
    valid ((E \land (\A j \st Ml_ j))
        \impl (\A j \st M_ j)).

(* Not from refs *)
(* Acyclic form of the `GeneralDecomposition` theorem with structure defined
   over `dep`endency relation (`dep i j` reads "j depends on i" or
   "i before j") (cf. GeneralDecomposition0). *)
Definition GeneralDecomposition1_def (dep : nat -> nat -> Prop) (E : prop) (E_ Ml_ M_ : nat -> prop) : Prop :=
    well_founded dep -> (* The `dep` relation is acyclic and well-founded *)
    (* If... *)
    (* (1) *)
    (forall i : nat,
            valid ((E \land (\A j \st ((\lift0 (dep j i)) \impl (M_ j))))
                \impl (E_ i))) ->
    (* (2) (b) *)
    (forall i : nat,
            valid (((E_ i) \land ((Ml_ i) \land (\A j \st ((\lift0 (dep j i)) \impl (M_ j)))))
                \impl (M_ i))) ->
    (* ...then *)
    (* (b) *)
    valid ((E \land (\A j \st Ml_ j))
        \impl (\A j \st M_ j)).

(* Not from refs *)
(* TODO: Generalize similarly to the Decomposition theorem(s). *)
Definition LocalDecomposition_def {State2 : Type} (f : State -> State2) (E1 : prop) (E2 : property State2) (F G H : prop) : Prop :=
    (* If... *)
    valid ((E2 \land (\map f (F \land E1)))
                \impl (\map f G)) ->
    valid ((E2 \land (\map f H))
                \impl (\univ_map f H)) ->
    valid (H
                \impl E1) ->
    valid ((\map f H)
                \impl E2) ->
    (* ...then *)
    valid ((\map f (F \land H))
                \impl (\map f (G \land H))).

(* Not from refs *)
(* TODO: Generalize similarly to the Decomposition theorem(s). *)
Definition LocalDecomposition0_def {State2 : Type} (r : State -> State2 -> Prop) (E1 : prop) (E2 : property State2) (F G H : prop) : Prop :=
    (* If... *)
    valid ((E2 \land (\rel_map r (F \land E1)))
                \impl (\rel_map r G)) ->
    valid ((E2 \land (\rel_map r H))
                \impl (\univ_rel_map r H)) ->
    valid (H
                \impl E1) ->
    valid ((\rel_map r H)
                \impl E2) ->
    (* ...then *)
    valid ((\rel_map r (F \land H))
                \impl (\rel_map r (G \land H))).

(* Not from refs *)
#[local] Definition ex_02_def {State2 : Type} (f : State -> State2) (F G H : prop) : Prop :=
    valid ((\map f F)
                \impl (\map f G)) ->
    valid ((\map f H)
                \impl (\univ_map f H)) ->
    valid ((\map f (F \land H))
                \impl (\map f (G \land H))).

End rules.

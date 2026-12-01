(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import Classical.
Require Import turtle.tla.TLA.
Require Import turtle.tla.lib.LL94_2_def.

#[local] Open Scope tla_scope.

Section ll94_2.

Context {State : Type}.
#[local] Notation prop := (property State).

(* ========================================================================== *)
(* The proof rules are from (unless otherwise stated `Not from ref`):         *)
(* [1]                                                                        *)
(* > Leslie Lamport. 1994. The temporal logic of actions. ACM Trans. Program. *)
(* > Lang. Syst. 16, 3 (May 1994), 872-923.                                   *)
(* > https://doi.org/10.1145/177492.177726                                    *)
(* ========================================================================== *)

(* ========================================================================== *)
(* Additional Rules                                                           *)
(* ========================================================================== *)

(* These rules are presumably only provable using `Classical` *)

Definition WF1_def {V : Type} (P Q N A : prop) (f : State -> V) : Prop :=
    valid (
        P \land [N]_f \impl (P ' \lor Q ')
    )
    /\ valid(
        P \land <<(N \land A)>>_f \impl Q '
    )
    /\ valid(
        P \impl \enabled <<A>>_f
    )
    -> valid(
        (([]([N]_f)) \land (\wf A \sub f))
        \impl
        (P \leadsto Q)
    ).

Definition WF2_def {Vf Vg : Type} (N M A B P F : prop) (f : State -> Vf) (g : State -> Vg) : Prop :=
    valid (
        <<(N \land B)>>_f \impl <<M>>_g
    )
    /\ valid (
        P \land (P ') \land <<(N \land A)>>_f \land \enabled <<M>>_g \impl B
    )
    /\ valid (
        P \land \enabled <<M>>_g \impl \enabled <<A>>_f
    )
    /\ valid (
        ([]([(N \land (\lnot B))]_f)) \land (\wf A \sub f) \land ([]F) \land (<>([](\enabled <<M>>_g))) \impl (<>([]P))
    )
    -> valid (
        (([]([N]_f)) \land (\wf A \sub f) \land ([]F)) \impl (\wf M \sub g)
    ).

Definition SF1_def {V : Type} (P Q N A F : prop) (f : State -> V) : Prop :=
    valid(
        (P \land ([N]_f)) \impl ((P ') \lor (Q '))
    )
    /\ valid(
        (P \land (<<(N \land A)>>_f)) \impl (Q ')
    )
    /\ valid(
        (([]P) \land ([]([N]_f)) \land ([]F)) \impl (<>(\enabled (<<A>>_f)))
    )
    -> valid(
        (([]([N]_f)) \land (\sf A \sub f) \land ([]F)) \impl (P \leadsto Q)
    ).

Definition SF2_def {Vf Vg : Type} (N M A B P F : prop) (f : State -> Vf) (g : State -> Vg) : Prop :=
    valid (
        (<<(N \land B)>>_f) \impl (<<M>>_g) 
    )
    /\ valid (
        P \land (P ') \land (<<(N \land A)>>_f) \impl B
    )
    /\ valid (
        P \land (\enabled (<<M>>_g)) \impl (\enabled (<<A>>_f))
    )
    /\ valid (
        (([]([(N \land (\lnot B))]_f)) \land (\sf A \sub f) \land ([]F) \land ([]<>(\enabled (<<M>>_g)))) \impl (<>([]P))
    )
    -> valid (
        (([]([N]_f)) \land (\sf A \sub f) \land ([]F)) \impl (\sf M \sub g)
    ).

End ll94_2.

(* ========================================================================== *)
(* Temporal Quantification                                                    *)
(* ========================================================================== *)

(* See `State` def in turtle.tla.lib.LL94_2 *)
#[local] Definition State (Id Var : Type) : Type := Id -> Var.

(* Not from refs *)
Definition FF4_def {Id Var : Type} (x : Id) (F G : property (State Id Var)) : Prop :=
    valid (F \impl \AA x \st F) -> (* x not free in F *)
        valid ((\AA x \st (F \lor G))
            \equiv (F \lor (\AA x \st G))).

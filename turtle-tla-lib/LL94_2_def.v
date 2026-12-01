(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

#[local] Open Scope tla_scope.

(* ========================================================================== *)
(* The proof rules are from (unless otherwise stated `Not from ref`):         *)
(* [1]                                                                        *)
(* > Leslie Lamport. 1994. The temporal logic of actions. ACM Trans. Program. *)
(* > Lang. Syst. 16, 3 (May 1994), 872-923.                                   *)
(* > https://doi.org/10.1145/177492.177726                                    *)
(* ========================================================================== *)

(* ========================================================================== *)
(* Temporal Quantification                                                    *)
(* ========================================================================== *)

(* The type of `State` is a function type from parametric variable-id type
   `Id` to a parametric value type `Var`. We do so as "quantification" rules
   that quantify over "variables" require us to define the state type such that
   we can express the meaning of two states agreeing on every variable except
   `x` (see `equal_up_to_x` below). In contrast, the other proof-rule files
   leave `State` undefined. *)
#[local] Definition State (Id Var : Type) : Type := Id -> Var.

(* The name `equal_up_to_x` is from Abadi and Merz's "On TLA as a Logic". It is
   referred to as `=_x` in [1]. *)
Definition equal_up_to_x {Id Var : Type} (x : Id) (s t : State Id Var) : Prop :=
    forall y, y <> x -> s y = t y.

Definition equal_up_to_x_refl_def {Id Var : Type} (x : Id) (s : State Id Var) : Prop :=
    equal_up_to_x x s s.

(* \EE `x`: `F` *)
Definition EExists {Id Var : Type} (x : Id) (F : property (State Id Var)) : property (State Id Var) :=
    RelMap (equal_up_to_x x) F.

(* \AA `x`: `F` *)
Definition FForall {Id Var : Type} (x : Id) (F : property (State Id Var)) : property (State Id Var) :=
    UniversalRelMap (equal_up_to_x x) F.

(* Use `\st` standing for "such that" instead of `:`. This avoids confusion
   with Coq's token `:` standing for "type of". *)
Notation "'\EE' x \st F" :=
    (EExists x F)
    (at level 100, x at level 0, F at level 100) : tla_scope.

Notation "'\AA' x \st F" :=
    (FForall x F)
    (at level 100, x at level 0, F at level 100) : tla_scope.

(* E1 from [1] *)
Definition EE1_def {Id Var : Type} (x : Id) (F : property (State Id Var)) : Prop :=
    valid (F \impl (\EE x \st F)).

(* E2 from [1] *)
Definition EE2_def {Id Var : Type} (x : Id) (F G : property (State Id Var)) : Prop :=
    valid ((\EE x \st G) \impl G) -> (* x not free in G *)
        valid (F \impl G) ->
            valid ((\EE x \st F) \impl G).

(* Not from refs *)
Definition EE3_def {Id Var : Type} (x : Id) (F G : property (State Id Var)) : Prop :=
    valid (F \impl G)
        -> valid ((\EE x \st F) \impl (\EE x \st G)).

(* Not from refs *)
Definition EE4_def {Id Var : Type} (x : Id) (F G : property (State Id Var)) : Prop :=
    valid ((\EE x \st F) \impl F) -> (* x not free in F *)
        valid ((\EE x \st (F \land G))
            \equiv (F \land (\EE x \st G))).

(* E1 from [1] adapted to \AA *)
Definition FF1_def {Id Var : Type} (x : Id) (F : property (State Id Var)) : Prop :=
    valid ((\AA x \st F) \impl F).

(* E2 from [1] adapted to \AA *)
Definition FF2_def {Id Var : Type} (x : Id) (F G : property (State Id Var)) : Prop :=
    valid (G \impl (\AA x \st G)) -> (* x not free in G *)
        valid (G \impl F) ->
            valid (G \impl (\AA x \st F)).

(* Not from refs *)
Definition FF3_def {Id Var : Type} (x : Id) (F G : property (State Id Var)) : Prop :=
    valid (F \impl G)
        -> valid ((\AA x \st F) \impl (\AA x \st G)).

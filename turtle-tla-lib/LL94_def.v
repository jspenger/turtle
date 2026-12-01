(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

Require Import turtle.tla.TLA.

#[local] Open Scope tla_scope.

Section ll94.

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
(* The Rules of Simple Temporal Logic                                         *)
(* ========================================================================== *)

Definition STL1_def (F : prop) : Prop :=
    valid F ->
        valid ([]F).

Definition STL2_def (F : prop) : Prop :=
    valid ([]F \impl F).

Definition STL3_def (F : prop) : Prop :=
    util_stuttering_closed F ->
        valid ([][]F \equiv []F).

Definition STL4_def (F G : prop) : Prop :=
    valid (F \impl G) ->
        valid ([]F \impl []G).

Definition STL5_def (F G : prop) : Prop :=
    valid (
        [](F \land G) \equiv
            []F \land []G
    ).

Definition STL6_def (F G : prop) : Prop :=
    (util_stuttering_closed F /\ util_stuttering_closed G) ->
        valid (
            <>[]F \land <>[]G
            \equiv
            <>[](F \land G)
        ).

Definition LATTICE_def (T : Type) (wf_rel : T -> T -> Prop) (F : prop) (H : T -> prop) (G : prop) : Prop :=
    (util_stuttering_closed G
    /\ (forall c : T, util_stuttering_closed (H c))
    (* The well-founded partial order `wf_rel` is of direction 'less-than'
       whereas Lamport's partial order `\succ` is of direction 'greater-than' *)
    /\ well_founded wf_rel
    /\ valid (
        F \impl (
            \A c \in T \st
                H c \leadsto
                    (G \lor (\E d \in T \st ((Lift0 (wf_rel d c)) \land (H d))))
        )
    ))
    ->
    valid (F \impl ((\E c \st (H c)) \leadsto G)).

(* Some of the presented proof rules could be strengthened. This applies to
        STL4 (for which the strengthened version is STL4_2 (Merz 2003)), TLA1,
        TLA2, INV1, LATTICE, F2. They are currently written in the form
        `valid A -> valid B`, and could be strengthened to
        `valid ([]A \impl B)`. `_R1` proves that the strengthened form implies
        the other.
   [2]
   > Stephan Merz. 2003. On the Logic of TLA+. Computing and Informatics. 22,
   > 3-4 (2003), 351-379
    *)

(* STL4 (Merz, 2003) *)
Definition STL4_2_def (F G : prop) : Prop :=
    valid (
        [](F \impl G) \impl
            ([]F \impl []G)).

(* Note: not from references *)
Definition _R1_def (F G : prop) : Prop :=
    valid ([]F \impl G)
        -> valid F
            -> valid G.

(* Note: not from references *)
Definition _R2_def (F G : prop) : Prop :=
    valid (F \impl G)
        -> valid F
            -> valid G.

(* ========================================================================== *)
(* The Basic Rules of TLA                                                     *)
(* ========================================================================== *)

Definition TLA1_def {V : Type} (P : prop) (f : State -> V) : Prop :=
    util_stuttering_closed P
    ->
    valid (
        (P \land (\unchanged f))
        \impl
        (P ')
    )
    ->
    valid (
        []P
        \equiv
        (P \land []([P \impl P ']_f))
    ).

Definition TLA2_def {Vf Vg : Type} (P A Q B : prop) (f : State -> Vf) (g : State -> Vg) : Prop :=
    valid (
        (P \land ([A]_f))
        \impl
        (Q \land ([B]_g))
    )
    ->
    valid (
        ([]P \land []([A]_f))
        \impl
        ([]Q \land []([B]_g))
    ).

(* ========================================================================== *)
(* Additional Rules                                                           *)
(* ========================================================================== *)

Definition INV1_def {V : Type} (I N : prop) (f : State -> V) : Prop :=
    util_stuttering_closed I ->
    valid (
        (I \land ([N]_f))
        \impl
        (I ')
    ) ->
    valid (
        (I \land ([]([N]_f)))
        \impl
        ([]I)
    ).

Definition INV2_def {V : Type} (I N : prop) (f : State -> V) : Prop :=
    util_stuttering_closed I ->
    valid (
        ([]I)
        \impl
        (
            ([]([N]_f))
            \equiv
            ([]([(N \land I \land I ')]_f))
        )
    ).

(* ========================================================================== *)
(* Quantification                                                             *)
(* ========================================================================== *)

Definition F1_def {T : Type} (F : T -> prop) (e : T) : Prop :=
    valid (
        (F e)
        \impl
        (\E c \st (F c))
    ).

Definition F2_def {T : Type} (F : T -> prop) (G : prop) : Prop :=
    valid (
        (\A c \st ((F c) \impl G))
    )
    ->
    valid(
        ((\E c \st (F c)) \impl G)
    ).

End ll94.

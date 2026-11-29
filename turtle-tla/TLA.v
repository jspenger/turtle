(* SPDX-License-Identifier: Apache-2.0 OR MIT *)

(* ========================================================================== *)
(* A TLA embedding in Coq based on Leslie Lamport's many works on the         *)
(* "temporal logic of actions". A good first reference is:                    *)
(* > Leslie Lamport. 1994. The temporal logic of actions. ACM Trans. Program. *)
(* > Lang. Syst. 16, 3 (May 1994), 872-923.                                   *)
(* > https://doi.org/10.1145/177492.177726                                    *)
(* If you find this interesting then also check out the official TLA+         *)
(* repositories:                                                              *)
(* > https://github.com/tlaplus                                               *)
(* This project is not affiliated with the TLA+/tlaplus project.              *)
(* ========================================================================== *)

(* ========================================================================== *)
(* Core definitions                                                           *)
(* ========================================================================== *)

Definition behavior (State : Type) : Type :=
    nat -> State.

Definition property (State : Type) : Type :=
    behavior State -> Prop.

(* |= `F`, i.e., F is true for all behaviors *)
Definition valid {State : Type} (F : property State) : Prop :=
    forall beh : behavior State, F beh.

(* ========================================================================== *)
(* Utility definitions                                                        *)
(* ========================================================================== *)

Definition util_monotone (f : nat -> nat) : Prop :=
    forall n, f n <= f (S n).

Definition util_surjective {A B : Type} (f: A -> B) : Prop :=
    forall y, exists x, f x = y.

Definition util_injective {A B : Type} (f: A -> B) : Prop :=
    forall x y, f x = f y -> x = y.

Definition util_stuttering_equivalent {State : Type} (b c : behavior State) : Prop :=
    exists f g : nat -> nat,
        util_monotone f
        /\ util_monotone g
        /\ util_surjective f
        /\ util_surjective g
        /\ (forall n : nat, b (f n) = c (g n)).

(* Stuttering equivalent with respect to relation `r`. *)
Definition util_stuttering_equivalent_rel {State1 State2 : Type} (r : State1 -> State2 -> Prop) (b : behavior State1) (c : behavior State2) : Prop :=
    exists f g : nat -> nat,
        util_monotone f
        /\ util_monotone g
        /\ util_surjective f
        /\ util_surjective g
        /\ (forall n : nat, r (b (f n)) (c (g n))).

Definition util_stuttering_closed {State : Type} (P : property State) : Prop :=
    forall b c : behavior State,
        util_stuttering_equivalent b c ->
            P b ->
                P c.

Definition util_stuttering_closure {State : Type} (P : property State) : property State :=
    fun c =>
        exists b : behavior State,
            util_stuttering_equivalent b c
            /\ P b.

Definition util_suffix {State : Type} (beh : behavior State) (k : nat) : behavior State :=
    fun j => beh (k + j).

(* ========================================================================== *)
(* TLA embedding                                                              *)
(* ========================================================================== *)

Section tla.
    Context {State : Type}.
    #[local] Notation prop := (property State).

    (* Lift Coq expressions. *)

    Definition Lift0 (p : Prop) : prop :=
        fun _ => p.
    Definition Lift1 (state_predicate : State -> Prop) : prop :=
        fun beh => state_predicate (beh 0).
    Definition Lift2 (action : State -> State -> Prop) : prop :=
        fun beh => action (beh 0) (beh 1).

    (* Temporal expressions (Part I). *)

    (* F ' *)
    Definition Prime (F : prop) : prop :=
        fun beh => F (util_suffix beh 1).

    (* []F *)
    Definition Always (F : prop) : prop :=
        fun beh => forall k : nat, F (util_suffix beh k).

    (* <>F *)
    Definition Eventually (F : prop) : prop :=
      fun beh => exists k : nat, F (util_suffix beh k).

    (* \enabled F *)
    (* Lamport's ENABLED is defined on "Actions" whereas this definition is on
       behaviors. *)
    Definition Enabled (F : prop) : prop :=
        fun beh => exists beh' : behavior State, beh' 0 = beh 0 /\ F beh'.

    (* Logic expressions. *)

    (* \lnot F *)
    Definition Not (F : prop) : prop :=
        fun beh => ~ F beh.

    (* F \land G *)
    Definition And (F G : prop) : prop :=
        fun beh => F beh /\ G beh.

    (* F \lor G *)
    Definition Or (F G : prop) : prop :=
        fun beh => F beh \/ G beh.

    (* F \impl G *)
    Definition Implication (F G : prop) : prop :=
        fun beh => F beh -> G beh.

    (* F \equiv G *)
    Definition Iff (F G : prop) : prop :=
        fun beh => F beh <-> G beh.

    (* \E x \in A : F(x) *)
    Definition Exists {A : Type} (F : A -> prop) : prop :=
        fun beh => exists x : A, F x beh.

    (* \A x \in A : F(x) *)
    Definition Forall {A : Type} (F : A -> prop) : prop :=
        fun beh => forall x : A, F x beh.

    (* \unchanged e, i.e. e' = e *)
    Definition Unchanged {V : Type} (e : State -> V) : prop :=
        Lift2 (fun s s' => e s = e s').

    (* Syntactic sugar. *)

    (* F \leadsto G *)
    Definition LeadsTo (F G : prop) : prop :=
        Always (Implication F (Eventually G)).

    (* [F]_e *)
    Definition Stutter (F : prop) {V : Type} (e : State -> V) : prop :=
        Or F (Unchanged e).

    (* <<A>>_e *)
    Definition NonStutter (A : prop) {V : Type} (e : State -> V) : prop :=
        And A (Not (Unchanged e)).

    (* \if A \then F \else G *)
    Definition IfThenElse (A F G : prop) : prop :=
        And (Implication A F) (Implication (Not A) G).

    (* Fairness. *)

    (* \wf F \sub e *)
    Definition WeakFairness {V : Type} (e : State -> V) (F : prop) : prop :=
        LeadsTo
            (Always (Enabled (NonStutter F e)))
            (NonStutter F e).

    (* \sf F \sub e *)
    Definition StrongFairness {V : Type} (e : State -> V) (F : prop) : prop :=
        LeadsTo
            (Always (Eventually (Enabled (NonStutter F e))))
            (NonStutter F e).

End tla.

Section tla_map.

    Context {St1 St2 : Type}.
    #[local] Notation prop1 := (property St1).
    #[local] Notation prop2 := (property St2).

    (* Temporal expressions (Part II). *)

    (* We depart from common TLA terminology for the naming of operators
        relating to 'temporal quantifiers' and 'refinement mappings'.
            The 'refinement mapping' operation as defined in 'The
        Existence of Refinement Mappings' by Lamport and Abadi in 1991
        corresponds closely to the `\map` operation here. 
            The 'existential temporal quantification' operation from
        TLA/TLAplus corresponds closely to the `\EE` operation in
        [tulip.tla.lib.LL94_2.v].
            The 'WITH' operation from from TLAplus corresponds closely to the
        `\subst` operation here.
        *)

    (* Map operator to transform/abstract a `property` from state `St1` to
            state `St2` along the abstraction function `f`. This is the
            (default) existential variant, c.f. `UniversalMap`.
                This definition is what typically is referred to as 'refinement
            mapping', where `f` is to be read as 'abstraction function'.
        *)
    (* \map `f` `F` *)
    Definition Map (f : St1 -> St2) (F : prop1) : prop2 :=
        fun beh2 =>
            exists beh1 : behavior St1,
                (util_stuttering_equivalent
                    (fun n : nat => f (beh1 n))
                    beh2)
                /\ (F beh1).

    (* \univ_map `f` `F` *)
    Definition UniversalMap (f : St1 -> St2) (F : prop1) : prop2 :=
        fun beh2 =>
            forall beh1 : behavior St1,
                (util_stuttering_equivalent
                    (fun n : nat => f (beh1 n))
                    beh2)
                -> (F beh1).

    (* Relational map operator to transform/abstract a `property` from state
        `St1` to state `St2` along the abstraction relation `r`. This is the
        (default) existential variant, c.f. `UniversalRelMap`.
            This definition is a generalization of the 'temporal existential
        quantification' operator. `\EE x: F` is equivalent to
        `\rel_map equal_up_to_x F` where `equal_up_to_x` is an abstraction
        relation that contains pairs of states that are equal for all
        variables that are not `x`. 
        *)
    (* \rel_map `r` `F` *)
    Definition RelMap (r : St1 -> St2 -> Prop) (F : prop1) : prop2 :=
        fun beh2 =>
            exists beh1: behavior St1,
                (util_stuttering_equivalent_rel r
                    beh1
                    beh2)
                /\ F beh1.

    (* \univ_rel_map `r` `F` *)
    Definition UniversalRelMap (r : St1 -> St2 -> Prop) (F : prop1) : prop2 :=
        fun beh2 =>
            forall beh1: behavior St1,
                (util_stuttering_equivalent_rel r
                    beh1
                    beh2)
                -> F beh1.

    (* The following are operators for the reverse direction named with prefix
        'pre' *)

    (* \premap `f` `F` *)
    Definition PreMap (f : St1 -> St2) (F : prop2) : prop1 :=
        fun beh1 =>
            exists beh2 : behavior St2,
                (util_stuttering_equivalent
                    (fun n : nat => f (beh1 n))
                    beh2)
                /\ (F beh2).

    (* \pre_univ_map `f` `F` *)
    Definition PreUniversalMap (f : St1 -> St2) (F : prop2) : prop1 :=
        fun beh1 =>
            forall beh2 : behavior St2,
                (util_stuttering_equivalent
                    (fun n : nat => f (beh1 n))
                    beh2)
                -> (F beh2).

    (* \pre_rel_map `r` `F` *)
    Definition PreRelMap (r : St1 -> St2 -> Prop) (F : prop2) : prop1 :=
        fun beh1 =>
            exists beh2 : behavior St2,
                (util_stuttering_equivalent_rel r
                    beh1
                    beh2)
                /\ F beh2.

    (* \pre_univ_rel_map `r` `F` *)
    Definition PreUniversalRelMap (r : St1 -> St2 -> Prop) (F : prop2) : prop1 :=
        fun beh1 =>
            forall beh2 : behavior St2,
                (util_stuttering_equivalent_rel r
                    beh1
                    beh2)
                -> F beh2.

    (* Substitution operator along function `f`. Equivalent to `PreMap f F`
        and `PreUniversalMap f F` under the hypothesis that `F` is stuttering
        closed.
        *)
    (* \subst `f` `F` *)
    Definition Substitution (f : St1 -> St2) (F : prop2) : prop1 :=
        fun beh1 =>
            F (fun n : nat => f (beh1 n)).

End tla_map.

(* ========================================================================== *)
(* Notation                                                                   *)
(* ========================================================================== *)

Declare Scope tla_scope.
Delimit Scope tla_scope with tla.

(* Use `valid F` instead of `|= F`. "Metaformulas" should by convention use
   their defined names to distinguish them from "TLA formulas". *)
(* Notation "|= F" :=
    (valid F)
    (at level 98, F at level 98) : tla_scope. *)

Notation "\lift0 expr" :=
    (Lift0 expr)
    (at level 20, right associativity) : tla_scope.

Notation "\lift1 expr" :=
    (Lift1 expr)
    (at level 20, right associativity) : tla_scope.

Notation "\lift2 expr" :=
    (Lift2 expr)
    (at level 20, right associativity) : tla_scope.

Notation "F '" :=
    (Prime F)
    (at level 10, left associativity) : tla_scope.

Notation "\primed F" :=
    (Prime F)
    (at level 10, F at level 10) : tla_scope.

Notation "[] F" :=
    (Always F)
    (at level 20, right associativity) : tla_scope.

Notation "\always F" :=
    (Always F)
    (at level 20, right associativity) : tla_scope.

Notation "<> F" :=
    (Eventually F)
    (at level 20, right associativity) : tla_scope.

Notation "\eventually F" :=
    (Eventually F)
    (at level 20, right associativity) : tla_scope.

Notation "\enabled F" :=
    (Enabled F)
    (at level 20, right associativity) : tla_scope.

Notation "\lnot F" :=
    (Not F)
    (at level 75, right associativity) : tla_scope.

Notation "F \land G" :=
    (And F G)
    (at level 80, right associativity) : tla_scope.

Notation "F \lor G" :=
    (Or F G)
    (at level 85, right associativity) : tla_scope.

Notation "F \impl G" :=
    (Implication F G)
    (at level 90, right associativity) : tla_scope.

Notation "F \equiv G" :=
    (Iff F G)
    (at level 90, no associativity) : tla_scope.

(* Use `\st` standing for "such that" instead of `:`. This avoids confusion
   with Coq's token `:` standing for "type of". *)
Notation "'\E' x \in T \st F" :=
    (Exists (fun x : T => F))
    (at level 100, x ident, T at level 99, F at level 100) : tla_scope.

Notation "'\E' x \st F" :=
    (Exists (fun x => F))
    (at level 100, x ident, F at level 100) : tla_scope.

Notation "'\A' x \in T \st F" :=
    (Forall (fun x : T => F))
    (at level 100, x ident, T at level 99, F at level 100) : tla_scope.

Notation "'\A' x \st F" :=
    (Forall (fun x => F))
    (at level 100, x ident, F at level 100) : tla_scope.

Notation "\unchanged F" :=
    (Unchanged F)
    (at level 20, right associativity) : tla_scope.

Notation "F \leadsto G" :=
    (LeadsTo F G)
    (at level 90, right associativity) : tla_scope.

Notation "[ F ]_ vars" :=
    (Stutter F vars)
    (at level 20, F at level 100, vars at level 0) : tla_scope.

Notation "\stutter F \sub vars" :=
    (Stutter F vars)
    (at level 20, F at level 100, vars at level 0) : tla_scope.

Notation "<< F >>_ vars" :=
    (NonStutter F vars)
    (at level 20, F at level 100, vars at level 0) : tla_scope.

Notation "\nonstutter F \sub vars" :=
    (NonStutter F vars)
    (at level 20, F at level 100, vars at level 0) : tla_scope.

Notation "\if P \then F \else G" :=
    (IfThenElse P F G)
    (at level 100, P at level 100, F at level 100, G at level 100, right associativity) : tla_scope.

(* Notation "'LET' x ':=' e 'IN' F" :=
    (let x := e in F)
    (at level 100, x ident, e at level 100, F at level 100, right associativity) : tla_scope. *)

Notation "\wf A \sub vars" :=
    (WeakFairness vars A)
    (at level 20, vars at level 0, A at level 100) : tla_scope.

Notation "\sf A \sub vars" :=
    (StrongFairness vars A)
    (at level 20, vars at level 0, A at level 100) : tla_scope.

Notation "\map f F" :=
    (Map f F)
    (at level 20, f at level 0, right associativity) : tla_scope.

Notation "\univ_map f F" :=
    (UniversalMap f F)
    (at level 20, f at level 0, right associativity) : tla_scope.

Notation "\rel_map r F" :=
    (RelMap r F)
    (at level 20, r at level 0, right associativity) : tla_scope.

Notation "\univ_rel_map r F" :=
    (UniversalRelMap r F)
    (at level 20, r at level 0, right associativity) : tla_scope.

Notation "\pre_map f G" :=
    (PreMap f G)
    (at level 20, f at level 0, right associativity) : tla_scope.

Notation "\pre_univ_map f G" :=
    (PreUniversalMap f G)
    (at level 20, f at level 0, right associativity) : tla_scope.

Notation "\pre_rel_map r G" :=
    (PreRelMap r G)
    (at level 20, r at level 0, right associativity) : tla_scope.

Notation "\pre_univ_rel_map r G" :=
    (PreUniversalRelMap r G)
    (at level 20, r at level 0, right associativity) : tla_scope.

Notation "\subst f G" :=
    (Substitution f G)
    (at level 20, f at level 0, right associativity) : tla_scope.

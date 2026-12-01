(* SPDX-License-Identifier: NoAssertionLicense *)

Require Import Stdlib.Strings.String.

Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.prelude_all.
Require Import turtle.compat.sail.riscv.examples.fib.thm_1_def.
Require Import turtle.compat.sail.riscv.examples.fib.thm_4_def.

#[local] Open Scope string_scope.
#[local] Open Scope tla_scope.

Definition non_trivial (F : property state) : Prop :=
        (exists beh, F beh)
                /\ (exists beh, ~ F beh).

Definition thm_7_non_trivial_def : Prop :=
        non_trivial impl_linked.

Definition thm_7_non_trivial_2_def : Prop :=
        non_trivial spec_linked.

Definition pc_at_exit (s : state) : Prop :=
        _pc_addr s = e_static "exit".

Definition thm_7_termination_def : Prop :=
        valid (impl_linked
                \impl <>[] \lift1 pc_at_exit).

Definition thm_7_termination_2_def : Prop :=
        valid (spec_linked
                \impl <>[] \lift1 pc_at_exit).

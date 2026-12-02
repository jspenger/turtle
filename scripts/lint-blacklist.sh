#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR MIT

set -u

USAGE="usage: $0 [-l LEVEL] FILE [FILE ...]"

if [ $# -eq 0 ]; then
    echo "$USAGE" >&2
    exit 2
fi

if [ "$1" = "-h" ] || [ "$1" = "--help" ]; then
    echo "$USAGE"
    exit 0
fi

LEVEL=1

if [ "$1" = "-l" ]; then
    LEVEL="$2"
    shift 2
fi

BLACKLIST_L1="admit
axiom
bypass_check
conjecture
context
cumulative
cumulativity
declare
definitional
drop
dump
extract
give_up
hypothes
include
load
loadpath
ltac2
ml +module
ml +path
ml *\$
native_compute
no_check
parameter
polymorph
primitive
private
redirect
register
rewrite +rule
rewrite *\$
sort
sorts
symbol
unset
universes
variable
<<:
<\+"

BLACKLIST_L2="$BLACKLIST_L1
add +(field|loadpath|ml|morphism|parametric|rec|relation|ring|search|setoid|zify)
add *\$
set +(allow|definitional|guard|implicit|nested|positivity|universe)
set *\$
::=
<:
arguments
attributes
back
canonical
class
coercion
constraint
derive
existing
export
generalizable
global
hint
implicit
import
infix
instance
ltac
notation
obligation
opaque
program
require
reset
restart
scope
strategy
structure
subclass
transparent
typeclass
undo
universe
vm_compute"

CHOICE="$BLACKLIST_L2"

if [ "$LEVEL" = 1 ]; then
    CHOICE="$BLACKLIST_L1"
fi

LC_ALL=C grep -HniEb --color=auto -- "$CHOICE" "$@"
case $? in
    0) echo "lint-blacklist ERR" >&2; exit 1 ;;
    1) echo "lint-blacklist OK" ;;
    *) echo "lint-blacklist ERR grep ERR" >&2; exit 2 ;;
esac

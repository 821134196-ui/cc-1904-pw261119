#!/bin/bash
# Run the bytecode validation executable under ocamlrun (the environment has
# no native OCaml toolchain).  Prints the peak RSS measured from
# /proc/self/status and fails if it exceeds 128 MiB.
set -euo pipefail
cd "$(dirname "$0")"
source ../env.sh
exec ocamlrun build/validate.byte

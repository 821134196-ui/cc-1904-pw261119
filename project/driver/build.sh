#!/bin/bash
# Build the bytecode validation executable from the Coq-extracted OCaml.
# Native linking is unavailable in this environment, so we produce bytecode
# and run it under ocamlrun (see run.sh).
set -euo pipefail

cd "$(dirname "$0")"
source ../env.sh

# 1. Regenerate the extracted model from the verified Coq sources.
( cd ../coq && coqc -w -deprecated Base.v && coqc -w -deprecated Model.v \
    && coqc -w -deprecated Extract.v )

# 2. Stage sources in build/ (module name follows the file name).  The
#    extracted file refers to the [node] constructors and the [V] module
#    unqualified, so open Model_support at its top.
rm -rf build && mkdir build
cp model_support.ml model_support.mli build/
{ echo "open Model_support"; cat ../coq/extracted/verified_model.ml; } \
  > build/verified_model.ml

# 2b. In Coq [VC] is literally [Node -> nat], so [do_write] reads a clock
#     component by application [(clocks s i) i].  After remapping [VC] onto
#     the opaque flat record [V.t], that one application must go through the
#     extracted getter [V.get].  This is the only direct VC application in
#     the extracted file; assert that before patching.
if ! grep -q "(s.clocks i i)" build/verified_model.ml \
   || [ "$(grep -c '(s.clocks i i)' build/verified_model.ml)" -ne 1 ]; then
  echo "patch precondition failed: expected exactly one '(s.clocks i i)'" >&2
  exit 1
fi
sed -i 's/(Stdlib.Int.succ (s.clocks i i))/(Stdlib.Int.succ (V.get (s.clocks i) i))/' \
  build/verified_model.ml
cp driver.ml build/

# 3. Bytecode compile (no native toolchain required).  Model_support comes
#    first: it declares the [node] sum type and the flat [V] clock record
#    referenced by the extraction directives.
( cd build
  ocamlc -c model_support.mli
  ocamlc -c model_support.ml
  ocamlc -c verified_model.ml
  ocamlc -c driver.ml
  ocamlc -o validate.byte model_support.cmo verified_model.cmo driver.cmo )

echo "built: $(pwd)/build/validate.byte"

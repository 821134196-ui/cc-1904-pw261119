# Source this file to use the local, root-less Coq/OCaml toolchain.
L=/workspace/tools/local
export PATH=$L/usr/bin:$PATH
export OCAMLLIB=$L/usr/lib/ocaml
export CAML_LD_LIBRARY_PATH=$L/usr/lib/ocaml/stublibs:$L/usr/lib/ocaml
export LD_LIBRARY_PATH=$L/usr/lib/x86_64-linux-gnu
export OCAMLFIND_CONF=$L/etc/ocamlfind.conf

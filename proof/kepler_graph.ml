(* Load after Flyspeck's definitions of tame graphs and isomorphism. *)
(* The VM proofs use last for a program counter. Flyspeck's sequence
   library uses it for the last element. The generated encoders use
   tgt for a cval tail, also the name of a real constant in Tame_defs.
   The traversal uses root for a graph, where the analysis library
   uses it for a function on real numbers. *)
prioritize_num();;
hide_constant "last";;
hide_constant "tgt";;
hide_constant "root";;
needs "../../proof/vm_prefix.ml";;
needs "../../proof/kepler_defs.ml";;
let needs = function
  | "../tame/defs.ml" -> ()
  | "../tame/layb5.ml" -> needs "../tame/fly_layb5.ml"
  | "../tame/layb8.ml" -> needs "../tame/fly_layb8.ml"
  | f -> needs f;;
needs "../../proof/tame_pathjob.ml";;
needs "../../proof/tame_original.ml";;
needs "../../proof/tame_all.ml";;

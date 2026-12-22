(* Load after Flyspeck's definitions of tame graphs and isomorphism. *)
needs "../../proof/vm_prefix.ml";;
needs "../../proof/kepler_defs.ml";;
let needs = function
  | "../tame/defs.ml" -> ()
  | "../tame/layb5.ml" -> needs "../tame/fly_layb5.ml"
  | f -> needs f;;
needs "../../proof/tame_pathjob.ml";;
needs "../../proof/tame_original.ml";;
needs "../../proof/tame_all.ml";;

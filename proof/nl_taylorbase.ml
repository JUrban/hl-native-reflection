needs "../../proof/nl_arith.ml";;
(* Modern HOL Light already has the finite numeral types. *)
let define_finite_type n = HAS_SIZE_DIMINDEX_RULE (parse_type (string_of_int n));;
let pred_num n = n -/ Num.num_of_int 1;;
needs "taylor/m_taylor.hl";;

(* Run the enumeration proofs with the actual graph constants. The OCaml
   bindings below replace the port's standalone definitions. *)
prioritize_num();;
parse_as_infix("::",(12,"right"));;
override_interface ("::", `CONS`);;
parse_as_infix("POWER",(24,"right"));;
parse_as_infix("////",(14,"right"));;
parse_as_infix("#?#",(16,"right"));;
new_type_abbrev("face",`:(num)list#bool`);;
new_type_abbrev("graph",`:((num)list#bool)list#num#(((num)list#bool)list)list#(num)list`);;

let sumn = prove
 (`sumn [] = 0 /\ sumn (CONS (x:num) xs) = x + sumn xs`,
  REWRITE_TAC[Seq.sumn;Seq.foldr]);;

let NC_CAT_APPEND = prove
 (`cat = APPEND`,
  REWRITE_TAC[FUN_EQ_THM] THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[Seq.cat;APPEND]);;

let flatten = prove
 (`flatten [] = [] /\ flatten (CONS (x:A list) xs) = APPEND x (flatten xs)`,
  REWRITE_TAC[Seq.flatten;Seq.foldr;NC_CAT_APPEND]);;

open Tame_defs;;
open Tame_defs2;;
open Import_tame_classification;;
let POWER = Hypermap.POWER;;
let seed_def = Tame_defs.SEED;;
let planeGraphsP_def = Tame_defs2.PlaneGraphsP;;
let planeGraphs_def = Tame_defs2.PlaneGraphs;;
let splitFace = PURE_REWRITE_RULE[Tame_defs2.C_EL] Tame_defs2.splitFace;;
let admissible3 = PURE_REWRITE_RULE[Seq.map_MAP] Import_tame_classification.admissible3;;
let tame12o = PURE_REWRITE_RULE[Tame_defs2.not_equal] Import_tame_classification.tame12o;;

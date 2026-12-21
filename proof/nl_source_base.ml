needs "../../proof/nl_flyspeck.ml";;
#load "unix.cma";;
let nc_text = Filename.concat (Sys.getcwd()) "../flyspeck/text_formalization";;
Unix.putenv "FLYSPECK_DIR" nc_text;;
if Sys.getenv_opt "FLYSPECK_SERIALIZATION" <> None
then failwith "Disable Flyspeck serialization before loading this proof";;
needs "../nl/nc_strict.ml";;
let nc_through name =
  let seq = Build.build_sequence_main_statement in
  do_list flyspeck_needs (fst(chop_list (1 + index name seq) seq));;
nc_through "leg/basics.hl";;

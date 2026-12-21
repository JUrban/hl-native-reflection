needs "../../proof/tame_parts.ml";;

let nc_part_fn = new_definition
 `nc_part_fn (tok:cval) start data =
    c_checkpart7 (Cexp_fst start) (Cexp_fst (Cexp_snd start))
                  (Cexp_fst (Cexp_snd (Cexp_snd start)))
                  (Cexp_snd (Cexp_snd (Cexp_snd start)))
                  (Cexp_fst data) (Cexp_fst (Cexp_snd data))
                  (Cexp_snd (Cexp_snd data))`;;

let nc_part_template =
  let p = time nc_tame_compile nc_part_fn in fun () -> p;;

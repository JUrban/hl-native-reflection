(* The exact V4 equations used by Candle, including its faster proved
   equations. They can come from the numerical fixture or the full port. *)
let nc_jet_eqs = map (fun th -> REWRITE_RULE[nl_sc] (SPEC_ALL th))
                     (nl_code_defs4 ());;

let nc_jet_compile equations =
  let add eq ((pc,_) as state) =
    let f = fst(strip_comb(lhand(concl eq))) in
    Printf.printf "NC_COMPILE %d %s\n%!" pc (fst(dest_const f));
    nc_compile_one state eq in
  rev_itlist add equations (1,[]);;

let nc_jets = time nc_jet_compile nc_jet_eqs;;
print_endline ("NC_JET_WORDS "^string_of_int (fst nc_jets));;

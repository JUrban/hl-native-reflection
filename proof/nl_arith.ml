needs "../../proof/nl_realanalysis.ml";;
load_path := "../formal":: !load_path;;
(* The verifier uses this decimal string solely to produce an OCaml float. *)
let approx_num_exp _ n = Printf.sprintf "%.17g" (Num.float_of_num n);;
override_interface ("XOR",mk_var("nc_ssr_xor",`:bool->bool->bool`));;
needs "arith_options.hl";;
Arith_options.base := 200;;
needs "arith/more_float.hl";;
needs "trig/series.hl";;
needs "lib/ssrbool.hl";;

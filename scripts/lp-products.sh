#!/bin/bash
# Time just the integer conversion, separately from any real LP replay.
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/kepler/products.log
NC_STOCK=1 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<'HOL'
use_file_raise_failure := true;;
let flyspeck_dir = Filename.concat (Sys.getcwd()) "../flyspeck/text_formalization";;
load_path := "../formal" :: flyspeck_dir :: !load_path;;
needs "../formal_lp/more_arith/arith_int.hl";;
needs "../../proof/kepler_products.ml";;
let nc_price b =
  let n = 20000 in
  let build i = Arith_int.my_mk_realintconst(num i) in
  let bs = build b in
  let xs = Array.init n (fun i ->
    mk_binop Misc_vars.mul_op_real (build (1 + (118374961 * i) mod 87236255628)) bs) in
  let measure name f =
    let start = Unix.gettimeofday() in
    Array.iter (fun x -> ignore(f x)) xs;
    Printf.printf "NC_MUL %s %d %.3f us\n%!" name b
        ((Unix.gettimeofday() -. start) *. 1.e6 /. float_of_int n) in
  let plain = Arith_int.my_real_int_mul_conv in
  nc_lp_cache 19;
  measure "baseline" plain;
  measure "cold" nc_lp_product;
  measure "warm" nc_lp_product;
  let h,m = nc_lp_stats() in
  Printf.printf "NC_MUL hit_count %d %d\n%!" h m;
  if h < n/2 || h+m <> 2*n then failwith "cache not exercised";
  Array.iteri (fun i x ->
    if i mod 100 = 0 && concl(plain x) <> concl(nc_lp_product x)
    then failwith "wrong product") xs;;
do_list nc_price [1;1000;12345;100000;100000000];;
let () =
  nc_lp_cache 1;
  let vals = map (Arith_int.my_mk_realintconst o num) [-1000;-1;0;1;2;43;200;100000] in
  let tms = allpairs (mk_binop Misc_vars.mul_op_real) vals vals in
  do_list (fun tm ->
    let th = Arith_int.my_real_int_mul_conv tm in
    do_list (fun x ->
      let answer = nc_lp_product x in
      if hyp answer <> [] || concl th <> concl answer then failwith "collision")
      [tm;tm]) tms;
  check_axioms(); print_endline "NC_PRODUCTS_OK";;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axE '(# *)?NC_PRODUCTS_OK' "$log"; then
    tail -25 "$log"
    exit 1
fi
grep -aE '^(# *)?NC_MUL ' "$log"

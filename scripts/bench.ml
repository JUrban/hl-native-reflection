let nc_bench_data bits =
  let g = Random.State.make [|20261221;bits|] in
  let make () =
    let bytes = Bytes.init (bits / 8) (fun _ -> Char.chr(Random.State.int g 256)) in
    let j = Bytes.length bytes - 1 in
    Bytes.set_uint8 bytes j (128 lor Bytes.get_uint8 bytes j);
    Ncbench.Big.of_bits (Bytes.to_string bytes) in
  let a = make () in a,make ();;

let nc_bench_term n =
  let bt = [|mk_const("BIT0",[]);mk_const("BIT1",[])|] in
  let rec loop i t =
    if i < 0 then mk_comb(mk_const("NUMERAL",[]),t)
    else let k = if Ncbench.Big.testbit n i then 1 else 0 in
         loop (i-1) (mk_comb(bt.(k),t)) in
  loop (Ncbench.Big.numbits n - 1) (mk_const("_0",[]));;

let nc_bench_one bits op route trial =
  let label = Printf.sprintf "%d %s %s %d" bits op route trial in
  Ncbench.run label 30 (fun () ->
    let a,b = nc_bench_data bits in
    let head,calc,native,standard =
      if op = "add" then `1 + 2`,Ncbench.Big.add,NATIVE_ADD_CONV,NUM_ADD_CONV
      else `1 * 2`,Ncbench.Big.mul,NATIVE_MULT_CONV,NUM_MULT_CONV in
    let tm = list_mk_comb(rator (rator head),[nc_bench_term a;nc_bench_term b]) in
    let expected = mk_eq(tm,nc_bench_term (calc a b)) in
    let conv = if route = "native" then native else standard in
    fun () ->
      let th = conv tm in
      fun () -> hyp th = [] && compare (concl th) expected = 0);;

let nc_bench bits op =
  let rec pairs i routes =
    if i <= 3 then
      let remain = List.filter (fun route -> nc_bench_one bits op route i) routes in
      pairs (i+1) (List.rev remain) in
  pairs 1 ["native"; "derived"];;

let nc_bench_all () =
  List.iter (fun k -> nc_bench k "add"; nc_bench k "mul")
    [64;256;1024;4096;16384;65536;262144;1000000];;

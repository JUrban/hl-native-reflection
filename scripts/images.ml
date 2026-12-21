let nc_export_images () =
  let f = open_out "../a1-images.txt" in
  List.iter (fun (name,def) ->
    Printf.fprintf f "%s " name;
    List.iter (fun t ->
      let n = dest_small_numeral (rand t) in
      if n < 0 || n >= 256 then failwith "bad byte";
      Printf.fprintf f "%02x" n) (dest_list (rhs (concl def)));
    output_char f '\n')
    ["copy",nc_copy_mc; "sum",nc_sum_mc; "search",nc_search_mc;
     "gcd",nc_gcd_mc; "add",bignum_add_mc; "mul",bignum_mul_mc];
  close_out f;;

nc_a1_check();;
nc_export_images();;

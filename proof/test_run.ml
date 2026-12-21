(* Integration controls. A failure at an earlier gate is not a pass. *)
needs "../../proof/a1.ml";;
needs "../../proof/conversions.ml";;

let nc_copy = REWRITE_RULE[nc_copy_mc] NC_COPY
and nc_sum = REWRITE_RULE[nc_sum_mc] NC_SUM
and nc_gcd = REWRITE_RULE[nc_gcd_mc] NC_GCD
and nc_search = REWRITE_RULE[nc_search_mc] NC_SEARCH;;

let nc_refuse why th a b =
  let before = x86_log() in
  let reason = try ignore (X86_RUN th a b); "accepted"
               with Failure msg -> msg in
  if reason <> "X86_RUN: " ^ why || x86_log() != before
  then failwith ("expected rejection for " ^ why ^ ", got " ^ reason);
  print_endline ("NC_REFUSED " ^ why);;

let nc_same th expected =
  if concl th <> expected || hyp th <> [] then failwith "unexpected native theorem";
  print_thm th; print_newline();;

let nc_test_alias = new_definition `nc_test_alias = nc_computes`;;

let nc_test_inputs () =
  nc_refuse "disabled" nc_copy `1` `0`;
  set_x86_run true;
  nc_refuse "wrong head" (REFL `0`) `0` `0`;
  nc_refuse "wrong head" (REWRITE_RULE[GSYM nc_test_alias] nc_copy) `0` `0`;
  nc_refuse "hypotheses" (ADD_ASSUM `T` nc_copy) `0` `0`;
  nc_refuse "expected a nonempty literal byte list" NC_COPY `0` `0`;
  let samebyte = WORD_REDUCE_CONV `word 328:byte` in
  nc_refuse "numeral exceeds capacity" (ONCE_REWRITE_RULE[SYM samebyte] nc_copy) `0` `0`;
  let alt = prove
   (`(\a b r:num. if (q:bool) then a = r else a = r) = (\a b r. a = r)`,
    REWRITE_TAC[COND_ID]) in
  nc_refuse "open relation" (GEN_REWRITE_RULE RAND_CONV [GSYM alt] nc_copy) `1` `0`;
  nc_refuse "expected numeral" nc_copy `1 + 1` `0`;
  nc_refuse "expected numeral" nc_copy `v:num` `0`;
  let z = mk_comb(mk_const("NUMERAL",[]),
                  mk_comb(mk_const("BIT0",[]),mk_const("_0",[]))) in
  nc_refuse "leading zero" nc_copy z `0`;
  nc_refuse "numeral exceeds capacity" nc_copy `18446744073709551616` `0`;
  nc_refuse "numeral exceeds capacity" nc_copy `1` `1`;
  nc_refuse "missing result" nc_search `0` `0`;;

let nc_test_results () =
  let count = length (x86_runs()) in
  nc_same (nc_apply nc_copy `18446744073709551615` `0`)
    `18446744073709551615 = 18446744073709551615`;
  let proof,a,b,r = hd (x86_runs()) in
  let code,x,y,z = hd (x86_log()) in
  if proof != nc_copy || code != nc_copy || a <> `18446744073709551615` ||
     b <> `0` || a <> r || x <> String.make 8 '\255' || y <> "" || z <> x
  then failwith "copy audit";
  nc_same (nc_apply nc_sum `0x0102030405060708` `0`)
    `nc_byte_sum 0x0102030405060708 = 36`;
  nc_same (nc_apply nc_sum `18446744073709551615` `0`)
    `nc_byte_sum 18446744073709551615 = 2040`;
  nc_same (nc_apply nc_search `384` `0`) `7 < 64 /\ bit 7 (word 384:int64)`;
  nc_same (nc_apply nc_gcd `1071` `462`) `gcd(1071,462) = 21`;
  nc_same (nc_apply nc_gcd `0` `0`) `gcd(0,0) = 0`;
  nc_same (nc_apply nc_gcd `17` `0`) `gcd(17,0) = 17`;
  let check conv standard tm =
    nc_same (conv tm) (concl (standard tm)) in
  check NATIVE_ADD_CONV NUM_ADD_CONV `18446744073709551615 + 1`;
  check NATIVE_MULT_CONV NUM_MULT_CONV `18446744073709551615 * 18446744073709551617`;
  check NATIVE_MULT_CONV NUM_MULT_CONV `0 * 0`;
  set_x86_run false;
  nc_refuse "disabled" nc_copy `0` `0`;
  if length (x86_runs()) <> count + 10 then failwith "wrong audit length";;

let nc_test_run () =
  nc_a1_check();
  nc_test_inputs();
  nc_test_results();
  nc_a1_check();
  print_endline "NC_RUN_OK";;

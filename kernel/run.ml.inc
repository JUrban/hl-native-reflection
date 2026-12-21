  (* Trusted extension, inside the abstract Hol module. All program and
     data arguments originate in terms. The caller cannot supply output. *)
  let nc_enable = ref false
  let set_x86_run b = nc_enable := b
  let nc_audit = ref ([]:(thm * string * string * string)list)
  let x86_log () = !nc_audit
  let nc_fail msg = failwith ("X86_RUN: " ^ msg)

  (* HOL numeral heads give bits from least to most significant. A zero
     immediately above _0 is a non-canonical leading zero. *)
  let nc_pack size tm =
    let bits = Bytes.make size '\000' in
    let rec loop i = function
      | Const("_0",_) -> Bytes.to_string bits
      | Comb(Const("BIT0",_),Const("_0",_)) -> nc_fail "leading zero"
      | Comb(Const(("BIT0" | "BIT1") as name,_),t) ->
          let j = i lsr 3 in
          if j >= size then nc_fail "numeral exceeds capacity";
          if name = "BIT1" then
            Bytes.set_uint8 bits j
              (Bytes.get_uint8 bits j lor (1 lsl (i land 7)));
          loop (i + 1) t
      | _ -> nc_fail "bad bit" in
    match tm with
    | Comb(Const("NUMERAL",_),t) -> loop 0 t
    | _ -> nc_fail "expected numeral"

  let nc_unpack bytes =
    let zero = mk_const("_0",[]) and tag = mk_const("NUMERAL",[]) in
    let b0 = mk_const("BIT0",[]) and b1 = mk_const("BIT1",[]) in
    let rec loop i t =
      if i < 0 then mk_comb(tag,t) else
      let byte = String.get_uint8 bytes (i lsr 3) in
      let t' =
        if byte land (1 lsl (i land 7)) <> 0 then mk_comb(b1,t)
        else if t == zero then t else mk_comb(b0,t) in
      loop (i - 1) t' in
    loop (8 * String.length bytes - 1) zero

  (* Retain the checked bytes in kernel order. Expanding every numeral
     is optional and is expensive for a long history. *)
  let x86_runs () =
    List.map (fun (th,x,y,z) -> th,nc_unpack x,nc_unpack y,nc_unpack z)
             (x86_log ())

  let nc_size limit t =
    let n = Int32.to_int (String.get_int32_le (nc_pack 4 t) 0) in
    if n < 0 || n > limit then nc_fail "size limit";
    n

  let nc_code t =
    let buf = Buffer.create 256 in
    let rec loop = function
      | Const("NIL",_) when Buffer.length buf > 0 -> Buffer.contents buf
      | Comb(Comb(Const("CONS",_),Comb(Const("word",_),n)),rest) ->
          if Buffer.length buf >= 1048576 then nc_fail "code limit";
          Buffer.add_string buf (nc_pack 1 n);
          loop rest
      | _ -> nc_fail "expected a nonempty literal byte list" in
    loop t

  let nc_call request count =
    let path = nc_monitor in
    let f = open_in_bin path in
    let image = Fun.protect ~finally:(fun () -> close_in f)
      (fun () -> really_input_string f (in_channel_length f)) in
    if nc_digest image <> nc_monitor_hash then nc_fail "monitor changed";
    let proc = Unix.open_process_args path [|path|] in
    let input,output = proc in
    let bytes =
      try
        output_string output request; close_out output;
        let echo = really_input_string input (String.length request) in
        if echo <> request then nc_fail "image or input mismatch";
        let result = really_input_string input count in
        (try ignore (input_char input); nc_fail "trailing output"
         with End_of_file -> result)
      with exn -> ignore (Unix.close_process proc); raise exn in
    if not (nc_process_ok (Unix.close_process proc)) then nc_fail "monitor failed";
    bytes

  let X86_RUN proof a b =
    if not (!nc_enable) then nc_fail "disabled";
    if x86_pin() = "" || x86_pin() <> nc_expected then nc_fail "bootstrap pin";
    if axioms() <> snd (!nc_snapshot) then nc_fail "axioms changed";
    let rec args acc = function
      | Comb(f,t) -> args (t::acc) f
      | Const("nc_computes",_) -> acc
      | _ -> nc_fail "wrong head" in
    if hyp proof <> [] then nc_fail "hypotheses";
    match args [] (concl proof) with
    | [c;m;n;p;k;flag;rel] ->
        if not (freesin [] rel) || type_vars_in_term rel <> []
        then nc_fail "open relation";
        let m = nc_size 1048576 m and n = nc_size 1048576 n
        and p = nc_size 1048576 p and k = nc_size 67108864 k in
        let status = match flag with
          | Const("F",_) -> 0 | Const("T",_) -> 1
          | _ -> nc_fail "expected status literal" in
        let code = nc_code c in
        let x = nc_pack (8*m) a and y = nc_pack (8*n) b in
        let header = Bytes.make 28 '\000' in
        Bytes.blit_string "NCR1" 0 header 0 4;
        List.iteri (fun i v -> Bytes.set_int32_le header (4+i*4) (Int32.of_int v))
                   [String.length code;m;n;p;k;status];
        let request = String.concat "" [Bytes.to_string header;code;x;y] in
        let bytes = try nc_call request (8*p)
          with End_of_file -> nc_fail "missing result" in
        let r = nc_unpack bytes in
        let fact = mk_comb(mk_comb(mk_comb(rel,a),b),r) in
        nc_audit := (proof,x,y,bytes)::(!nc_audit);
        Sequent([],fact)
    | _ -> nc_fail "wrong arity"

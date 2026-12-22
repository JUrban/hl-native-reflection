(* Inspect the actual kernel log. All records must specialize one closed
   interpreter theorem. Write only the two input byte strings, never an
   OCaml value or a theorem. The output is empty and the status is true. *)
let nc_vm_audit =
  let head,pattern = strip_comb(concl(nc_vm_program 0 0)) in
  let code,tail = match pattern with
  | [c;_;_;p;k;flag;rel] when p = `0` && k = `67108864` && flag = `T` ->
      c,[p;k;flag;rel]
  | _ -> failwith "unexpected VM interface" in
  let write ch (prog,x,y,z) =
    let f,args = strip_comb (concl prog) in
    let size s = String.length s in
    let fits s n = size s mod 8 = 0 && n = mk_small_numeral (size s / 8) in
    match args with
    | c::m::n::rest when f = head && hyp prog = [] &&
        aconv c code && List.for_all2 aconv rest tail &&
        fits x m && fits y n && z = "" ->
      Stdlib.output_binary_int ch (size x); Stdlib.output_binary_int ch (size y);
      output_string ch x; output_string ch y
    | _ -> failwith "unexpected native observation" in
  fun path prior ->
    set_x86_run false;
    check_axioms();
    let history = x86_log() in
    let ng = length history - length prior in
    if ng < 0 || snd(chop_list ng history) != prior
    then failwith "audit prefix changed";
    let ch = Stdlib.open_out_bin path in
    Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
      output_string ch "NCA1";
      Stdlib.output_binary_int ch (length prior);
      Stdlib.output_binary_int ch ng;
      List.iter (write ch) (List.rev history));
    Printf.printf "NC_VM_AUDIT %d %d\n%!" (length prior) ng;;

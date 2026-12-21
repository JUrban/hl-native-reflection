needs "Library/words.ml";;

(* Disposable session, before any x86 proofs. The names, shape and types are
   right, but the definition below authorizes every program. The kernel must
   not accept even a harmless conclusion in this environment. *)
let nc_wrong = new_definition
 `nc_computes (c:(8)word list) (m:num) (n:num) (p:num) (k:num)
              (status:bool) (R:num->num->num->bool) <=> T`;;

let nc_wrong_call = prove
 (`nc_computes [word 195] 0 0 0 0 F (\a b r. r = 0)`,
  REWRITE_TAC[nc_wrong]);;

let () =
  set_x86_run true;
  let result = try ignore (X86_RUN nc_wrong_call `0` `0`); "accepted"
               with Failure msg -> msg in
  if result <> "X86_RUN: bootstrap pin" || x86_runs() <> [] then
    failwith ("bad bootstrap check: " ^ result);
  print_endline "NC_ALTERED_REJECTED";;

  (* Private to Hol. No API installs a pin or an observation. *)
  let nc_type_defs = ref ([]:(string * string * string * term)list)
  let nc_snapshot = ref ("",[]:string * thm list)

  let nc_digest str =
    let path = "/usr/bin/sha256sum" in
    let proc = Unix.open_process_args path [|path|] in
    let input,output = proc in
    let line =
      try output_string output str; close_out output; input_line input
      with exn -> ignore (Unix.close_process proc); raise exn in
    if not (nc_process_ok (Unix.close_process proc)) ||
       String.length line <> 67 || String.sub line 64 3 <> "  -"
    then failwith "X86_RUN: cannot compute pin";
    String.sub line 0 64

  let nc_freeze () =
    let axs = axioms() in
    let data = ("native-compute/1",types(),constants(),definitions(),
                !nc_type_defs,axs) in
    let hash = nc_digest (Marshal.to_string data [Marshal.No_sharing]) in
    nc_snapshot := hash,axs

  let x86_pin () = fst (!nc_snapshot)

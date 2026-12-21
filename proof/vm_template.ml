needs "../../proof/vm_data.ml";;

let nc_imm op n = Int64.logor (Int64.of_int op)
                    (Int64.shift_left (Int64.of_int n) 32);;

let nc_trailer pos =
  let at = nc_num_var "nc_at" in
  let jump = nc_vm_cell (nc_imm 1 pos) true in
  let dup = INST [rand(rand(lhand(concl jump))),nc_tail]
                 (nc_vm_cell 0x305L false) in
  let a,b = CONJ_PAIR(UNDISCH dup) in
  let c = CONJUNCT1(MP (INST [mk_comb(`SUC`,at),at] jump) b) in
  let th = GENL [nc_pr;at] (DISCH (lhand(concl dup)) (CONJ a c)) in
  rand(lhand(concl dup)),th;;

let nc_template (entry,f,pos,prefix) =
  let ret = entry+1 and start = entry+2 in
  let trailer,done_th = nc_trailer pos in
  let data = `NUMERAL nc_tail` and mid = nc_num_var "mid" in
  let rule = SPECL [nc_pr;nc_ix entry;nc_ix ret;nc_ix start;nc_ix pos;
                    f;data;mid;trailer;nc_val_var "x";nc_val_var "y"]
                NC_LITERAL_TASK in
  let rule = CONV_RULE (LAND_CONV (funpow 4 RAND_CONV
    (LAND_CONV (LAND_CONV NUM_SUC_CONV)))) rule in
  let push = nc_cell_at start (nc_imm 4 ret) data in
  let halt = nc_cell_at ret 0L (rand(lhand(concl push))) in
  let skip = nc_cell_at entry (nc_imm 1 start) (rand(lhand(concl halt))) in
  let inst = INST [rand(rand(lhand(concl skip))),nc_template_bits] prefix in
  let jump,both = CONJ_PAIR inst in
  let part,call = CONJ_PAIR both in
  let enter,part = CONJ_PAIR (MP skip part) in
  let stop,part = CONJ_PAIR (MP halt part) in
  let value,rest = CONJ_PAIR (MP push part) in
  let main = MP rule (end_itlist CONJ [jump;enter;stop;value;rest;call;done_th]) in
  let x = rand(hd(hyp main)) in
  let main = INST [mk_comb(`nc_fetch`,x),nc_pr] main in
  let closed = PROVE_HYP (SPEC x NC_SUFFIX) main in
  if hyp closed <> [] then failwith "nc_template: unresolved code";
  entry+5,f,trailer,closed;;

let nc_literal_with load (size,f,trailer,rule) call =
  let g,args = strip_comb call in
  match args with
  | [tok;x;y] when g = f && is_var tok && frees x = [] && frees y = [] ->
      let m,b,left = load x trailer in
      let n,a,right = nc_literals y b in
      let sub = [rand a,nc_tail; b,nc_num_var "mid";
                 x,nc_val_var "x"; y,nc_val_var "y"] in
      let th = MP (INST sub rule) (CONJ right left) in
      let run = snd(strip_exists (lhand(concl th))) in
      let program = rand(hd(snd(strip_comb run))) in
      size+m+n,program,th
  | _ -> failwith "nc_literal_instance: expected f tok x y";;

let nc_literal_instance = nc_literal_with nc_literals;;

(* Interface to the trusted observation. A trace of X86 states ending at
   the sentinel is a hypothesis, never an axiom in this stock HOL proof. *)
needs "../../proof/observe.ml";;

let NC_RADIX = prove
 (`!m. 256 EXP (8*m) = 2 EXP (64*m)`,
  GEN_TAC THEN REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV);;

let NC_PACK = prove
 (`!m a. a < 2 EXP (64*m) ==>
         LENGTH (bytelist_of_num (8*m) a) = 8*m /\
         num_of_bytelist (bytelist_of_num (8*m) a) = a`,
  SIMP_TAC[LENGTH_BYTELIST_OF_NUM; NUM_OF_BYTELIST_OF_NUM; NC_RADIX; MOD_LT]);;

let NC_MEMORY = prove
 (`!m x s. read (memory :> bytelist(x,8*m)) s =
           bytelist_of_num (8*m) (bignum_from_memory (x,m) s)`,
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; bytelist; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[through; read; o_THM]);;

let NC_UNPACK = prove
 (`!m x s. num_of_bytelist (read (memory :> bytelist(x,8*m)) s) =
           bignum_from_memory (x,m) s`,
  SIMP_TAC[NC_MEMORY; NUM_OF_BYTELIST_OF_NUM; NC_RADIX; MOD_LT;
           BIGNUM_FROM_MEMORY_BOUND]);;

let NC_INPUT = prove
 (`!m x s a. a < 2 EXP (64*m) /\
             read (memory :> bytelist(x,8*m)) s = bytelist_of_num (8*m) a
             ==> bignum_from_memory (x,m) s = a`,
  MESON_TAC[NC_PACK; NC_UNPACK]);;

let NC_OBSERVE_RUN = prove
 (`!c m n p k status R pc x y z stackpointer returnaddress a b s u.
     nc_computes c m n p k status R /\
     nc_layout c m n p k pc x y z stackpointer /\
     bytes_loaded s (word pc) c /\
     read RIP s = word pc /\ read RSP s = stackpointer /\
     read (memory :> bytes64 stackpointer) s = returnaddress /\
     C_ARGUMENTS [word p;z;word m;x;word n;y] s /\
     a < 2 EXP (64*m) /\ b < 2 EXP (64*n) /\
     read (memory :> bytelist(x,8*m)) s = bytelist_of_num (8*m) a /\
     read (memory :> bytelist(y,8*n)) s = bytelist_of_num (8*n) b /\
     nc_path x86 (\v. read RIP v = returnaddress) s u /\
     bytes_loaded u (read RIP u) [word 204] /\
     (status ==> C_RETURN u = word 0)
     ==> R a b (num_of_bytelist (read (memory :> bytelist(z,8*p)) u))`,
  REPEAT GEN_TAC THEN DISCH_THEN
    (CONJUNCTS_THEN2 (LABEL_TAC "certificate") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `bignum_from_memory (x,m) s = a /\ bignum_from_memory (y,n) s = b`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NC_INPUT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "certificate" (fun cert ->
    let spec = funpow 3 CONJUNCT2 (REWRITE_RULE[nc_computes] cert) in
    let call = UNDISCH (SPECL
      [`pc:num`;`x:int64`;`y:int64`;`z:int64`;`stackpointer:int64`;
       `returnaddress:int64`;`a:num`;`b:num`] spec) in
    let args = tl (snd (strip_comb (concl call))) in
    MP_TAC(ISPECL (args @ [`s:x86state`;`u:x86state`;`returnaddress:int64`])
      NC_OBSERVE) THEN REWRITE_TAC[call]) THEN
  ASM_REWRITE_TAC[NC_UNPACK] THEN MESON_TAC[]);;

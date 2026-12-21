(* The bootstrap ends with this definition. Load immediately after x86 base. *)
needs "x86/proofs/base.ml";;

let nc_layout = new_definition
 `nc_layout c m n p k pc x y (z:int64) (stackpointer:int64) <=>
    nonoverlapping (z,8*p) (word_sub stackpointer (word k),k+8) /\
    ALLPAIRS nonoverlapping
      [(z,8*p); (word_sub stackpointer (word k),k+8)]
      [(word pc:int64,LENGTH (c:byte list)); (x:int64,8*m); (y:int64,8*n)] /\
    nonoverlapping (x,8*m) (y,8*n) /\
    nonoverlapping (word pc:int64,LENGTH c) (x,8*m) /\
    nonoverlapping (word pc:int64,LENGTH c) (y,8*n)`;;

let nc_computes = new_definition
 `nc_computes c m n p k status R <=>
    m < 2 EXP 64 /\ n < 2 EXP 64 /\ p < 2 EXP 64 /\
    !pc x y z stackpointer returnaddress a b.
      nc_layout c m n p k pc x y z stackpointer
      ==> ensures x86
           (\s. bytes_loaded s (word pc) c /\
                read RIP s = word pc /\ read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                C_ARGUMENTS [word p;z;word m;x;word n;y] s /\
                bignum_from_memory (x,m) s = a /\
                bignum_from_memory (y,n) s = b)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                ((status ==> C_RETURN s = word 0) ==>
                  R a b (bignum_from_memory (z,p) s)))
           (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bignum(z,p);
                       memory :> bytes(word_sub stackpointer (word k),k+8)])`;;

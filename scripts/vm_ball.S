/* Insert in a disposable copy of vm.S. In the test build enter after
   the two straight-line functions, with their operands still in place.
   In the timing build enter on the jump to either function. */
.Lraw:
    xor ecx,ecx
#ifndef CROSS_CHECK
    sub rbx,25
    jbe .Lfail
#endif
    jmp .Lproduct
.Lrounded:
    mov ecx,1
#ifndef CROSS_CHECK
    sub rbx,37
    jbe .Lfail
#endif
.Lproduct:
#ifdef CROSS_CHECK
    cmp rbp,64
    jb .Lfail
    lea rsi,[rbp-32]
    cmp rax,rsi
    jne .Lfail
    cmp rdx,-1
    jne .Lfail
    test r9,r9
    jne .Lfail
    cmp [rsp+r12+VALUES],r8
    jne .Lfail
    sub rbp,64
#else
    cmp r12,96
    jb .Lfail
    sub r12,96
#endif
    cmp rbp,HSIZE-64
    ja .Lfail
    cmp qword ptr [rsp+r12+VALUES+8],0
    jne .Lfail
    mov r13,[rsp+r12+VALUES]
    lea rdi,[rsp+r12+VALUES]
    lea rsi,[rsp+HEAP]
    mov rdx,rbp
    /* Put the C stack below the entire VM working area. */
    sub rsp,0x4000008
    call ball_product
    add rsp,0x4000008
    test eax,eax
    jz .Lfail
    lea rax,[rbp+32]
    mov rdx,-1
    add rbp,64
    jmp .Lpush

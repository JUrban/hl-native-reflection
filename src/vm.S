/* Experimental evaluator for the cval language. SysV nc_computes ABI.
   m,x = instruction count and array. n,y = count and reversed list of
   tagged naturals. One input word t prefixes ((t mod 2,t div 2),tail).
   No output buffer. A zero status requires reaching HALT with number 1.

   R15/R14 program and length, R13 pc, R12 value stack size (bytes),
   RBP heap size (bytes), RBX remaining fuel. Every slot has two limbs
   and a saved heap frontier. An all-ones high limb tags a pair offset.
   Neither stack nor heap is assumed zero on entry. */
.intel_syntax noprefix
.equ HEAP,-0x3ffffd0
.equ VALUES,-0x1000000
.equ HSIZE,(VALUES-HEAP) & -32
.equ VSIZE,-VALUES
.text
.global nc_vm
nc_vm:
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    mov r15,rcx
    mov r14,rdx
    xor r13d,r13d
    xor ebp,ebp
    xor eax,eax
    xor edx,edx
    cmp r8,0x40000
    ja .Lfail
    test r8,r8
    jz .Lstart
.Linput:
    mov rcx,[r9]
    mov esi,ecx
    and esi,1
    shr rcx,1
    mov [rsp+rbp+HEAP],rsi
    mov qword ptr [rsp+rbp+HEAP+8],0
    mov [rsp+rbp+HEAP+16],rcx
    mov qword ptr [rsp+rbp+HEAP+24],0
    mov [rsp+rbp+HEAP+32],rbp
    mov qword ptr [rsp+rbp+HEAP+40],-1
    mov [rsp+rbp+HEAP+48],rax
    mov [rsp+rbp+HEAP+56],rdx
    lea rax,[rbp+32]
    mov rdx,-1
    add rbp,64
    add r9,8
    dec r8
    jnz .Linput
.Lstart:
    mov rbx,0x1000000000000
    xor r12d,r12d
    jmp .Lpush
.Lloop:
    dec rbx
    jz .Lfail
    cmp r13,r14
    jae .Lfail
    mov r10,[r15+r13*8]
    inc r13
    movzx edi,r10b
    shr r10,8
    movzx ecx,r10b
    shl ecx,5
    mov rsi,r12
    sub rsi,rcx
    jbe .Lfail
    mov rax,[rsp+rsi+VALUES-32]
    mov rdx,[rsp+rsi+VALUES-24]
    shr r10,8
    movzx ecx,r10b
    shl ecx,5
    mov rsi,r12
    sub rsi,rcx
    jbe .Lfail
    mov r8,[rsp+rsi+VALUES-32]
    mov r9,[rsp+rsi+VALUES-24]
    shr r10,8
    movzx ecx,r10b
    shl ecx,5
    sub r12,rcx
    jbe .Lfail
    shr r10,8
    cmp edi,5
    je .Lpush
    cmp edi,6
    je .Lpair
    cmp edi,7
    je .Lfst
    cmp edi,8
    je .Lsnd
    cmp edi,4
    je .Llit
    cmp edi,3
    je .Lreturn
    cmp edi,2
    je .Lcond
    cmp edi,1
    je .Ljump
    test edi,edi
    jz .Lhalt
    cmp edi,9
    je .Lispair
    cmp edi,10
    je .Lequal
    cmp rdx,-1
    je .Lfail
    cmp r9,-1
    je .Lfail
    cmp edi,11
    je .Lless
    cmp edi,12
    je .Ladd
    cmp edi,13
    je .Lsub
    cmp edi,14
    je .Lmul
    cmp edi,15
    je .Ldivide
    cmp edi,16
    je .Ldivide
    jmp .Lfail
.Lcond:
    cmp rdx,-1
    je .Ljump
    or rax,rdx
    jnz .Lloop
.Ljump:
    mov r13,r10
    jmp .Lloop
.Lreturn:
    test r9,r9
    jnz .Lfail
    mov r13,r8
    /* Rewind only on numerical return. Every retained slot was built
       before its own frontier, and no older slot has been modified. */
    cmp rdx,-1
    je .Lpush
    mov rbp,[rsp+r12+VALUES-16]
    jmp .Lpush
.Llit:
    mov rax,r10
    xor edx,edx
    jmp .Lpush
.Lpair:
    cmp rbp,HSIZE
    jae .Lfail
    mov [rsp+rbp+HEAP],rax
    mov [rsp+rbp+HEAP+8],rdx
    mov [rsp+rbp+HEAP+16],r8
    mov [rsp+rbp+HEAP+24],r9
    mov rax,rbp
    mov rdx,-1
    add rbp,32
    jmp .Lpush
.Lfst:
    cmp rdx,-1
    jne .Lzero
    mov rdx,[rsp+rax+HEAP+8]
    mov rax,[rsp+rax+HEAP]
    jmp .Lpush
.Lsnd:
    cmp rdx,-1
    jne .Lzero
    mov rdx,[rsp+rax+HEAP+24]
    mov rax,[rsp+rax+HEAP+16]
    jmp .Lpush
.Lispair:
    cmp rdx,-1
    je .Lone
    jmp .Lzero
.Lequal:
    cmp rdx,r9
    jne .Lzero
    cmp rdx,-1
    je .Lfail
    cmp rax,r8
    je .Lone
    jmp .Lzero
.Lless:
    cmp rax,r8
    sbb rdx,r9
    jc .Lone
    jmp .Lzero
.Ladd:
    add rax,r8
    adc rdx,r9
    jc .Lfail
    cmp rdx,-1
    je .Lfail
    jmp .Lpush
.Lsub:
    sub rax,r8
    sbb rdx,r9
    jc .Lzero
    jmp .Lpush
.Lmul:
    or r9,rdx
    jnz .Lfail
    mul r8
    jmp .Lpush
.Ldivide:
    test r9,r9
    jnz .Lfail
    test r8,r8
    jz .Lbyzero
    cmp edi,16
    je .Llong
    cmp r8,2
    je .Lhalf
    mov rcx,0x10000000000
    cmp r8,rcx
    jne .Llong
    shrd rax,rdx,40
    shr rdx,40
    jmp .Lpush
.Lhalf:
    shrd rax,rdx,1
    shr rdx,1
    jmp .Lpush
.Lbyzero:
    cmp edi,16
    je .Lpush
    jmp .Lzero
.Llong:
    /* The model has no DIV. Here the quotient must fit one limb. */
    cmp rdx,r8
    jae .Lfail
    mov ecx,64
.Lbit:
    add rax,rax
    adc rdx,rdx
    jc .Lsubtract
    cmp rdx,r8
    jb .Lnext
.Lsubtract:
    sub rdx,r8
    inc rax
.Lnext:
    dec ecx
    jnz .Lbit
    cmp edi,16
    cmove rax,rdx
    xor edx,edx
    jmp .Lpush
.Lzero:
    xor eax,eax
    xor edx,edx
    jmp .Lpush
.Lone:
    mov eax,1
    xor edx,edx
.Lpush:
    cmp r12,VSIZE
    jae .Lfail
    mov [rsp+r12+VALUES],rax
    mov [rsp+r12+VALUES+8],rdx
    mov [rsp+r12+VALUES+16],rbp
    add r12,32
    jmp .Lloop
.Lhalt:
    test rdx,rdx
    jnz .Lfail
    cmp rax,1
    jne .Lfail
    xor eax,eax
    jmp .Ldone
.Lfail:
    mov eax,1
.Ldone:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
.section .note.GNU-stack,"",@progbits

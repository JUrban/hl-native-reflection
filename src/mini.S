/* S = 2*k. Compute the maximum upper endpoint over k midpoint-radius boxes. */
.intel_syntax noprefix
.text
.global nc_mini
nc_mini:
    mov rdi, [rcx]
    mov eax, 1
    test rdi, rdi
    jz .Lret
    cmp rdi, 0x40000001
    jae .Lret
    lea r8, [rdi+rdi]
    mov edx, 1
    xor r9d, r9d
.Lloop:
    mov rcx, r8
    sub rcx, rdx
    imul rcx, rdx
    add rcx, r8
    inc rcx
    cmp r9, rcx
    cmovb r9, rcx
    add rdx, 2
    cmp rdx, r8
    jb .Lloop
    mov [rsi], r9
    xor eax, eax
.Lret:
    ret
.section .note.GNU-stack,"",@progbits

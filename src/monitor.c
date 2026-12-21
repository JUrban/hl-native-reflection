/* Linux/x86-64 one-call observer. The traced child never reports success.
   Only its parent reads a result, and only at the return breakpoint. */
#define _GNU_SOURCE
#include <errno.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/resource.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

#if !defined(__linux__) || !defined(__x86_64__) || defined(__ILP32__)
#error "This observer needs Linux on x86-64 (LP64)"
#endif

struct request {
    char magic[4];
    uint32_t size, m, n, p, k, status;
};
_Static_assert(sizeof(struct request) == 28, "wire layout");
enum { MAX_CODE = 1 << 20, MAX_LIMBS = 1 << 20, MAX_STACK = 64 << 20 };
#ifndef TIME_LIMIT
#define TIME_LIMIT 10
#endif

static size_t page;
static pid_t child = -1;

static _Noreturn void reject(const char *msg) {
    if (child > 0) {
        kill(child, SIGKILL);
        waitpid(child, NULL, 0);
    }
    fprintf(stderr, "native monitor: %s\n", msg);
    exit(1);
}

static void receive(void *dst, size_t n) {
    if (fread(dst, 1, n, stdin) != n) reject("short request");
}

static void send_bytes(const void *src, size_t n) {
    if (fwrite(src, 1, n, stdout) != n) reject("short write");
}

static size_t rounded(size_t n) {
    return ((n ? n : 1) + page - 1) / page * page;
}

/* Private mappings. Empty arrays have distinct bases too. */
static unsigned char *region(size_t n) {
    size_t r = rounded(n);
    unsigned char *addr = mmap(NULL, r + 2 * page, PROT_NONE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (addr == MAP_FAILED ||
        mprotect(addr + page, r, PROT_READ | PROT_WRITE))
        reject("cannot map guarded region");
    return addr + page;
}

static unsigned char *load(size_t n, int prot) {
    unsigned char *addr = region(n);
    receive(addr, n);
    if (mprotect(addr, rounded(n), prot)) reject("cannot set protection");
    return addr;
}

static _Noreturn void enter(void) {
    /* At the stop the parent will install the initial registers. Only this
       trusted setup executes in the child before the filter is active. */
    struct sock_filter insn[] = {
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS)
    };
    struct sock_fprog filter = {1, insn};
    if (ptrace(PTRACE_TRACEME, 0, 0, 0) ||
        prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) ||
        prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &filter))
        _exit(1);
    __asm__ volatile ("int3\n\tud2" ::: "memory");
    __builtin_unreachable();
}

static void stop(struct user_regs_struct *regs) {
    int status;
    siginfo_t info;
    if (waitpid(child, &status, 0) != child) reject("wait failed");
    if (WIFEXITED(status) || WIFSIGNALED(status)) {
        child = -1;
        reject("child exited or was killed");
    }
    if (!WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP ||
        ptrace(PTRACE_GETSIGINFO, child, 0, &info) ||
        info.si_code != SI_KERNEL ||
        ptrace(PTRACE_GETREGS, child, 0, regs))
        reject("expected a breakpoint");
}

int main(void) {
    struct request h;
    struct user_regs_struct regs;
    const struct rlimit zero = {0, 0};
    long pagesize = sysconf(_SC_PAGESIZE);
    if (pagesize != 4096 || setrlimit(RLIMIT_CORE, &zero))
        reject("unsupported platform");
    page = (size_t)pagesize;
    if (!__builtin_cpu_supports("bmi2") || !__builtin_cpu_supports("adx") ||
        !__builtin_cpu_supports("bmi") || !__builtin_cpu_supports("lzcnt") ||
        !__builtin_cpu_supports("popcnt"))
        reject("missing integer instruction support");
    receive(&h, sizeof h);
    if (memcmp(h.magic, "NCR1", 4) || !h.size || h.size > MAX_CODE ||
        h.m > MAX_LIMBS || h.n > MAX_LIMBS || h.p > MAX_LIMBS ||
        h.k > MAX_STACK || h.status > 1)
        reject("invalid request");
    unsigned char *code = load(h.size, PROT_READ | PROT_EXEC);
    unsigned char *x = load(8 * h.m, PROT_READ);
    unsigned char *y = load(8 * h.n, PROT_READ);
    if (fgetc(stdin) != EOF || ferror(stdin)) reject("trailing data");
    unsigned char *z = region(8 * h.p);
    unsigned char *stack = region(h.k + 8);
    uintptr_t sp = (uintptr_t)stack + rounded(h.k + 8) - 8;
    unsigned char *ret = region(1);
    *ret = 0xcc;
    if (mprotect(ret, page, PROT_READ | PROT_EXEC)) reject("no breakpoint");
    memcpy((void *)sp, &ret, sizeof ret);

    child = fork();
    if (child < 0) reject("fork failed");
    if (!child) enter();
    alarm(TIME_LIMIT);
    stop(&regs);
    if (ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_EXITKILL))
        reject("cannot ensure child cleanup");
    regs.rip = (uintptr_t)code;
    regs.rsp = sp;
    regs.rdi = h.p; regs.rsi = (uintptr_t)z;
    regs.rdx = h.m; regs.rcx = (uintptr_t)x;
    regs.r8  = h.n; regs.r9  = (uintptr_t)y;
    if (ptrace(PTRACE_SETREGS, child, 0, &regs) ||
        ptrace(PTRACE_CONT, child, 0, 0))
        reject("could not enter guest");
    stop(&regs);
    /* Linux reports RIP immediately AFTER the one-byte INT3. */
    if (regs.rip != (uintptr_t)ret + 1 || regs.rsp != sp + 8)
        reject("wrong return site or stack");
    if (h.status && regs.rax) reject("error status");
    if (h.p) {
        struct iovec local = {z, 8 * h.p}, remote = local;
        if (process_vm_readv(child, &local, 1, &remote, 1, 0)
              != (ssize_t)local.iov_len)
            reject("cannot read output");
    }
    int w;
    if (kill(child, SIGKILL) || waitpid(child, &w, 0) != child ||
        !WIFSIGNALED(w) || WTERMSIG(w) != SIGKILL)
        reject("child cleanup failed");
    child = -1;
    alarm(0);
    /* Echo exactly the bytes from the mappings, followed by the fixed output. */
    send_bytes(&h, sizeof h);
    send_bytes(code, h.size);
    send_bytes(x, 8 * h.m);
    send_bytes(y, 8 * h.n);
    send_bytes(z, 8 * h.p);
    return fflush(stdout) == 0 ? 0 : 1;
}

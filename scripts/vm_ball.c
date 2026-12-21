/* Offline experiment on trusted exports only. The proof and monitor never
   load this code. See vm_ball.S for the convention at the two sites. */
#include <stdint.h>
#include <string.h>
typedef __uint128_t num;
typedef struct { uint64_t lo, hi; } value;
typedef struct { value a, b; } pair;
typedef struct { value v; uint64_t frontier, padding; } slot;
typedef struct { uint64_t p, n, size; } ball;
_Static_assert(sizeof(pair) == 32 && sizeof(slot) == 32, "VM layout");

uint64_t raw_calls, rounded_calls;

static inline int unpack(const pair *heap, uint64_t top, value x, ball *out) {
    if (x.hi != UINT64_MAX || x.lo >= top || (x.lo & 31)) return 0;
    pair t = heap[x.lo/32];
    if (t.a.hi != UINT64_MAX || t.a.lo >= x.lo || (t.a.lo & 31)) return 0;
    pair m = heap[t.a.lo/32];
    if (t.b.hi || m.a.hi || m.b.hi) return 0;
    num size = (num)m.a.lo + m.b.lo + t.b.lo;
    if (size > UINT64_MAX) return 0;
    *out = (ball){m.a.lo, m.b.lo, size};
    return 1;
}

static inline value limbs(num n) {
    return (value){(uint64_t)n, (uint64_t)(n >> 64)};
}

int ball_product(const slot *args, pair *heap, uint64_t top, int rounded) {
    ball a, b;
    if (!unpack(heap,top,args[2].v,&a) || !unpack(heap,top,args[1].v,&b)) return 0;
    /* p+n is bounded by the product of the two one-limb sizes. */
    num p = (num)a.p*b.p + (num)a.n*b.n;
    num n = (num)a.p*b.n + (num)a.n*b.p;
    num r = (num)a.size*b.size - (p+n);
    if (rounded) {
        num pos = p > n ? (p-n) >> 40 : 0;
        n = n > p ? (n-p) >> 40 : 0;
        p = pos;
        r = (r >> 40) + 2;
        ++rounded_calls;
    } else ++raw_calls;
    pair fresh[2] = {{limbs(p), limbs(n)}, {{top,UINT64_MAX}, limbs(r)}};
#ifdef CROSS_CHECK
    return memcmp(heap+top/32,fresh,sizeof fresh) == 0;
#else
    memcpy(heap+top/32,fresh,sizeof fresh);
    return 1;
#endif
}

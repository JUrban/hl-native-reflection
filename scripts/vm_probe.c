/* Untrusted offline benchmark. Only run exported programs on trusted data.
   No observation or theorem comes from either build of this driver. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>

extern uint64_t nc_vm(uint64_t, void *, uint64_t, const void *, uint64_t, const void *);
extern const unsigned char nc_vm_end[];
static uint64_t prog[1 << 20], stream[1 << 18];
uint64_t freq[1 << 20];

static size_t read_words(const char *file, uint64_t *buf, size_t capacity) {
    FILE *f = fopen(file,"rb");
    if (!f) exit(3);
    size_t n = fread(buf,1,capacity,f);
    if (ferror(f) || (n & 7) || getc(f) != EOF || fclose(f)) exit(4);
    return n/8;
}
static double cpu(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t)) exit(5);
    return t.tv_sec + 1e-9*t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t m = read_words(argv[1],prog,sizeof(prog));
    size_t n = read_words(argv[2],stream,sizeof(stream));
#if !defined(COUNT) && !defined(OFFLINE_BALL)
    FILE *f = fopen("build/vm.bin","rb");
    unsigned char image[987];
    if (!f || fread(image,1,sizeof(image),f) != sizeof(image) ||
        getc(f) != EOF || fclose(f) ||
        (uintptr_t)nc_vm_end - (uintptr_t)nc_vm != sizeof(image) ||
        memcmp((const void *)nc_vm,image,sizeof(image))) return 10;
#endif
    double t = cpu();
    uint64_t status = nc_vm(0,NULL,m,prog,n,stream);
    if (status) return 11;
    double elapsed = cpu()-t;
#ifdef OFFLINE_BALL
    extern uint64_t raw_calls, rounded_calls;
    fprintf(stderr,"products %" PRIu64 " %" PRIu64 "\n",raw_calls,rounded_calls);
#endif
    fprintf(stderr,"accepted %zu words %zu tokens %.6f CPU seconds\n",m,n,elapsed);
#ifdef COUNT
    for (size_t i = 0; i < m; ++i)
        printf("%zu %" PRIu64 "\n", i, freq[i]);
#endif
    return 0;
}

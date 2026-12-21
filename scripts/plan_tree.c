/* Read a preorder degree stream. Emit cuts in postorder, with a record
   for each complete subtree group or checked branch point. No proof
   relies on this planner getting sizes, degrees or hint offsets right. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define DEPTH 128
#define DEGREE 4096
typedef struct { uint32_t nodes, hints, fuel; } Size;
static Size counts[DEPTH][DEGREE];
static unsigned path[DEPTH], seen, budget, limit, maxfuel;

static int large(Size a) { return a.nodes > budget || a.hints > limit; }
/* Empty stacks need one step. A singleton consumes a step before
   visiting its children. For two or more siblings the checker recurses
   on the first alone and on the rest, each with one fewer step. */
static unsigned siblings(const Size *s, int n) {
    if (!n) return 1;
    unsigned depth = s[n-1].fuel;
    for (int i=n-2; i>=0; i--)
        depth = 1 + (depth > s[i].fuel ? depth : s[i].fuel);
    return depth;
}

static void emit(int level, unsigned start, unsigned width, unsigned hint, Size total) {
    if (!large(total) && maxfuel < total.fuel) maxfuel = total.fuel;
    printf("%u %u %u %u %u", start, width, hint, total.hints, total.nodes);
    for (int i=0; i<level; i++) printf(" %u", path[i]);
    putchar('\n');
}

static Size plan(int level) {
    int lo = getchar_unlocked(), hi = getchar_unlocked();
    if (level >= DEPTH || lo < 0 || hi < 0) exit(2);
    int d = lo + 256*hi;
    if (d == 65535) { seen++; return (Size){1,1,2}; }
    if (d > DEGREE) exit(2);
    Size total = {1,0,0}, *sizes = counts[level];
    unsigned first = seen;
    for (int i=0; i<d; i++) {
        path[level]=i;
        Size a = plan(level+1);
        sizes[i]=a;
        total.nodes+=a.nodes;
        total.hints+=a.hints;
    }
    total.fuel = 1 + siblings(sizes,d);
    if (large(total)) {
        int i=0;
        while (i<d) {
            Size a=sizes[i];
            int j=i+1;
            if (!large(a)) {
                while (j<d && j-i<64) {
                    Size b={a.nodes+sizes[j].nodes,a.hints+sizes[j].hints,0};
                    if (large(b)) break;
                    a=b;
                    j++;
                }
            }
            a.fuel = siblings(sizes+i,j-i);
            emit(level,i,j==d ? 0 : j-i,first,a);
            first+=a.hints;
            i=j;
        }
    }
    return total;
}

int main(int argc, char **argv) {
    if (argc != 3 || !(budget=atoi(argv[1])) || !(limit=atoi(argv[2]))) return 1;
    Size root=plan(0);
    if (getchar()!=EOF || ferror(stdin)) return 2;
    emit(0,0,0,0,root);
    fprintf(stderr,"maximum planned forest7 depth %u\n",maxfuel);
    return 0;
}

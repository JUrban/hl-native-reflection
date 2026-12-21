# Which graphs must the computation cover?

The [upstream development](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/REPORT.md)
splits tame plane graphs according to the size of their largest face.
Case `p = 0` starts with a triangle. The target is that every tame graph
in this case is isomorphic to a graph in a fixed nine-element archive.
An enumeration can reach isomorphic copies many times.

## What do the C programs measure?

Run `make tame-bench`. The [driver](scripts/tame_bench.py) builds two
unmodified C programs from the pinned revision and times six alternating
pairs on one logical CPU. Each traversal writes its list of final graphs.
The [measurements](results/tame-bench.json) are on CPU 87 of the shared
development Xeon under parallel proof load, GCC with `-O3`.

| C program | Median wall time | Visited | Machine 7 worklist pops | Final graphs |
| --- | ---: | ---: | ---: | ---: |
| `tame_enum.c` | 0.573 s | 312,763 | — | 501 |
| `sp_enum7.c` | 1.531 s | 312,763 | 322,945 | 501 |

The first program drops some children before putting them on the worklist.
Machine 7 also pops 10,182 final candidates that it rules out. The second
program records this count as `x_step6`, since machines 6 and 7 share
this traversal. Its larger count 488,424 includes additional discarded
children of an earlier machine. All twelve lists have the same SHA-256.

These are unverified enumerations. The second program also checks
diagnostics about the pruning advice. Neither timing includes a proof
of coverage or verification of the isomorphisms to the archive.
The reported 67.7 s in Candle for this case includes kernel computation on
another host. A4 still needs the transfer from machine 7 to the graph
theorem in HOL Light and a verified native implementation.

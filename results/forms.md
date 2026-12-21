# A1 instruction forms

Counts include each instruction once per program. The tests sample each
form with a safe address for memory operands. Branches, PUSH, POP and
RET use the upstream branch, stack and call harnesses. The external
INT3 observation is covered separately in [the proof](../proof/observe.ml).

| Program | Bytes | Instructions | SHA-256 |
| --- | ---: | ---: | --- |
| copy | 7 | 3 | `13c434857ace6df1e2933c339652522e9e7d1eac20bf9ca2b436b72386df9a06` |
| sum | 145 | 36 | `17a8bdaef43e8aa3eda704630e7615c755dcbfb63029a4fe1163d395647c3d17` |
| search | 17 | 5 | `44a048b9bbd97632e6e9b151646da7b0b3a581517175e1a681769363e71abc9b` |
| gcd | 42 | 15 | `5a02d3692bd61008fa9729fd6a3d1b62e8c6bdb3ca0d72e571c8d35a89a4b1b0` |
| add | 185 | 60 | `2ec605ad88338f62739324fed88147729e3a723be4197eb5480d07eee6153216` |
| mul | 133 | 48 | `1a0e0e86181e6fd1a5cfc6a2e15f5babb80f0e0c99b4097a895e7b68f0ba954e` |

| Form | Count | Test bytes or harness |
| --- | ---: | --- |
| `adc r64,i8` | 5 | 4883d000 |
| `adc r64,m64` | 2 | 4813442420 |
| `adc r64,r64` | 1 | 4911d6 |
| `add r64,i8` | 2 | 4983c408 |
| `add r64,r64` | 9 | 4801ca |
| `and r64,i32` | 8 | 4881e1ff000000 |
| `bsf r64,m64` | 1 | 480fbc542420 |
| `cmovb r64,r64` | 6 | 480f42c2 |
| `cmovne r64,r64` | 1 | 490f45c0 |
| `cmp r64,r64` | 6 | 4839d0 |
| `dec r64` | 6 | 49ffc8 |
| `endbr64` | 2 | f30f1efa |
| `inc r64` | 7 | 48ffc2 |
| `jb rel8` | 2 | branch |
| `jbe rel8` | 1 | branch |
| `je rel8` | 5 | branch |
| `jmp rel8` | 3 | branch |
| `jne rel8` | 8 | branch |
| `lea r64,addr` | 2 | 4c8d24c1 |
| `mov m64,r64` | 11 | 4889442420 |
| `mov r32,i32` | 3 | b801000000 |
| `mov r64,m64` | 9 | 488b442420 |
| `mov r64,r64` | 15 | 4889c1 |
| `mul m64` | 1 | 48f7642420 |
| `or r64,r64` | 1 | 4809d0 |
| `pop r64` | 6 | stack |
| `push r64` | 6 | stack |
| `ret` | 8 | call |
| `shr r64,i8` | 8 | 48c1e808 |
| `sub r64,r64` | 8 | 4829d0 |
| `test r64,r64` | 7 | 4885c0 |
| `xor r32,r32` | 1 | 31d2 |
| `xor r64,r64` | 6 | 4d31d2 |

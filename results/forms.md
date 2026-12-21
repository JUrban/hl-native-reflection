# Native instruction forms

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
| mini | 72 | 22 | `2f7316a94189c0ce6c2fddc139a203e1e16133e0fa69f7d230342f99ac67b1c5` |
| vm | 987 | 231 | `6ef55d95de808b0a06aa85b2cac9489f961252ca20aca2be922bb9943d7fbe09` |

| Form | Count | Test bytes or harness |
| --- | ---: | --- |
| `adc r64,i8` | 5 | 4883d000 |
| `adc r64,m64` | 2 | 4813442420 |
| `adc r64,r64` | 3 | 4911d6 |
| `add r64,i8` | 7 | 4983c408 |
| `add r64,r64` | 12 | 4801ca |
| `and r32,i8` | 1 | 83e601 |
| `and r64,i32` | 8 | 4881e1ff000000 |
| `bsf r64,m64` | 1 | 480fbc542420 |
| `cmovb r64,r64` | 7 | 480f42c2 |
| `cmove r64,r64` | 1 | 480f44c2 |
| `cmovne r64,r64` | 1 | 490f45c0 |
| `cmp r32,i8` | 19 | 83ff05 |
| `cmp r64,i32` | 4 | 4881ff01000040 |
| `cmp r64,i8` | 11 | 4883faff |
| `cmp r64,r64` | 15 | 4839d0 |
| `dec r32` | 1 | ffc9 |
| `dec r64` | 8 | 49ffc8 |
| `endbr64` | 2 | f30f1efa |
| `imul r64,r64` | 1 | 480fafca |
| `inc r64` | 10 | 48ffc2 |
| `ja rel32` | 1 | branch |
| `jae rel32` | 2 | branch |
| `jae rel8` | 3 | branch |
| `jb rel32` | 3 | branch |
| `jb rel8` | 5 | branch |
| `jbe rel32` | 3 | branch |
| `jbe rel8` | 1 | branch |
| `je rel32` | 23 | branch |
| `je rel8` | 14 | branch |
| `jmp rel32` | 14 | branch |
| `jmp rel8` | 10 | branch |
| `jne rel32` | 7 | branch |
| `jne rel8` | 13 | branch |
| `lea r64,addr` | 4 | 4c8d24c1 |
| `mov m64,i32` | 3 | 48c744242000000000 |
| `mov m64,r64` | 24 | 4889442420 |
| `mov r32,i32` | 8 | b801000000 |
| `mov r32,r32` | 1 | 89ce |
| `mov r64,i32` | 2 | 48c7c2ffffffff |
| `mov r64,m64` | 21 | 488b442420 |
| `mov r64,r64` | 24 | 4889c1 |
| `movabs r64,i64` | 2 | 48bb0000000000000100 |
| `movzx r32,r8` | 4 | 410fb6fa |
| `mul m64` | 1 | 48f7642420 |
| `mul r64` | 1 | 49f7e0 |
| `or r64,r64` | 3 | 4809d0 |
| `pop r64` | 12 | stack |
| `push r64` | 12 | stack |
| `ret` | 10 | call |
| `sbb r64,r64` | 2 | 4c19ca |
| `shl r32,i8` | 3 | c1e105 |
| `shr r64,1` | 2 | 48d1e9 |
| `shr r64,i8` | 13 | 48c1e808 |
| `shrd r64,r64,i8` | 2 | 480facd028 |
| `sub r64,r64` | 14 | 4829d0 |
| `test r32,r32` | 1 | 85ff |
| `test r64,r64` | 13 | 4885c0 |
| `xor r32,r32` | 14 | 31d2 |
| `xor r64,r64` | 6 | 4d31d2 |

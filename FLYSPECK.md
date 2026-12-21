# Can we use the rule on Flyspeck?

## What is the input?

We use the [Candle project's frozen NL corpus](https://github.com/JUrban/flyspeck-candle-project/tree/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4).
A source can generate many individual inequalities. A record identifies one
of them by source name and index. In the ordinary case the record supplies
a box in six real variables and a list of programs. A certificate describes
a tree of subdivisions of the box. Each leaf chooses a program whose value
must be negative throughout that sub-box.

After `make setup` run

```sh
make corpus
python3 scripts/corpus.py | diff -u results/nl-inventory.json -
```

The [inventory](results/nl-inventory.json) is a file check only. The script
joins the parameter list, final table and two result archives by record.
For 5,196 older certificates there is a replacement V4 result with the same
source, index and reported statement digest. The replacements keep the
statements fixed according to those reports. We still need to reconstruct
the HOL terms and compare each theorem to its target. The digests serve
only as cross-checks.

| Route | Records | Work to check |
|---|---:|---|
| Ordinary V4 | 23,182 | 17,986 original V4 streams plus 5,196 replacements |
| Sharp | 5 | Monotonicity, point values and six ordinary sub-boxes |
| Arc | 4 | Transformation to arctangent and side conditions |
| Legacy | 51 | Source verifier |
| Total | 23,242 | 812 sources |

For each ordinary stream `scripts/corpus.py` checks that each split chooses
an axis in 1 through 6, each leaf a valid program index and the last token
empties the work list for the first time. The 86,889,799 bytes describe
17,391,869 leaves, at most 34,610 per record and at most 56 pending cells.
We follow the upstream [route selection](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4/onesess/ksreplay.py).
Counting token files would include obsolete files and partial proofs.

`build/corpus.tsv` contains the selected stream paths, SHA-256 digests and
both original and selected `prove_seconds` from the **upstream Candle runs**.
The selected ordinary records sum to 234,654.54 seconds. This is a different
workload from the original mixed fleet. Seven special records have no
`prove_seconds` field. We leave those cells empty. These figures do not
measure our host or the cost of certificate search.

## What has replayed?

`make candle nl-sources` after setup materializes ordinary definitions
from Candle's `compute.ml` and the pinned NL proofs under `build/nl/`.
The checker represents a value as either a natural number or a pair.
A ball `((p,n),r)` denotes midpoint `(p-n)/s` and radius `r/s`. At
scale `s = 2^40` the arithmetic includes a proof about outward rounding
of products. [The first port](proof/nl_cval.ml) replays through `NL_BSUBN`
with ordinary HOL Light inference. Register spellings such as `al` and `bp`
are hidden during parsing so that local variable names have their intended
meaning. No Candle proof object or evaluation rule is imported.

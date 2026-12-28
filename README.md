# FairAllocation — proof-verified tallying and apportionment

Lean 4 formalizations of the rules by which votes are counted and
shares are divided, each with machine-checked guarantees. Core Lean
only: no Mathlib, no `sorry`, and the axioms of every headline
theorem are printed at the end of its file.

Proportional allocation is usually computed with floating-point
arithmetic and trusted. This line gives the counting and allocation
rules a form in which their correctness can be proved (Q.E.D.) and
rechecked by anyone: the total comes out exact, and no party is ever
given less than its lower quota or more than its upper quota.

## Contents

| File | Rule | Main guarantee |
|---|---|---|
| `FairAllocation.lean` | The quota framework of apportionment | the lower quotas never over-allocate; the leftover seats never outnumber the parties with a positive remainder; the allocation sums to exactly the number of seats, with every party at its lower or upper quota |

Further files will treat the largest-remainder rule in its strict
form (leftover seats ordered by remainder size), the D'Hondt method
and its monotonicity, tally checkers, and the fairness of lotteries —
one new verified file per week.

## Method

Each file models one counting or allocation rule in a deliberately
abstract, discrete form — votes and seats as natural numbers, exact
shares compared as scaled integers against the total, never as
floating point — and proves the correctness of the rule *inside the
model*: that a total is exact, that a bound always holds, that a
checker is sound.

## Honest note

These are formal prototypes of the rules, not an election system.
They do not run elections. They give counting and allocation *rules*
a form in which their guarantees can be proved and rechecked by
anyone. Judgement of the models themselves is left to the reader.

## Verification

CI compiles every `.lean` file in the repository root with Lean
4.36.0 on each push. The same check runs locally with:

    lean FairAllocation.lean

## Author and license

Takeo Yamamoto (GitHub: Takeo140)

Apache License 2.0 — see `LICENSE`.


## Maintenance Status & Disclaimer

This repository is published **as-is for archival and reference purposes only**. It is not actively maintained and will not receive future updates.

- **Issues & Pull Requests:** Not accepted. Bug reports, feature requests, and PRs will not be reviewed or merged.
- **Provenance & Verification:** Code and documentation in this repository include AI-generated content. Real-world physical behavior and safety constraints have not been verified.
- **Liability:** Provided "AS IS" without warranty of any kind. Use, modify, and redistribute at your own risk. You are free to fork this repository and continue development independently.
- **License:** Apache License 2.0

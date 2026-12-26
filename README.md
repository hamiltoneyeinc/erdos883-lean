# Erdős Problem #883 (`JSP-000734`) — Complete Lean 4 Formalization

**Author:** Christopher Hamilton ([ORCID 0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615)) | **Zenodo DOI:** [10.5281/zenodo.24760128](https://doi.org/10.5281/zenodo.24760128)

Complete, unconditional, axiom-clean Lean 4 formalization of **both** questions of **Erdős Problem #883** ([erdosproblems.com/883](https://www.erdosproblems.com/883), Justin Sun Prize catalog entry [`JSP-000734`](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000734)):

1. **Part (i) (`Erdos883.erdos_883.parts.i`):** For every `n : ℕ`, every subset `A ⊆ {1, ..., n}` with `|A| > ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋`, and every odd `l` with `3 ≤ l ≤ ⌊n/3⌋ + 1`, the coprime graph `coprimeGraph.induce A` contains a simple cycle of length `l`.
2. **Part (ii) (`Erdos883.erdos_883.parts.ii`):** For every `l ≥ 1` and all sufficiently large `n` (uniformly over `A`), every subset `A ⊆ {1, ..., n}` with `|A| > ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋` contains a copy of the complete tripartite graph `K_{1,l,l}` in `coprimeGraph.induce A`.

## Statement Fidelity & Trust Guarantee

- **Verbatim upstream statements:** `Erdos883.coprimeGraph`, `Erdos883.erdos_883.parts.i`, and `Erdos883.erdos_883.parts.ii` match Google DeepMind's [`FormalConjectures/ErdosProblems/883.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/883.lean) verbatim, and `SimpleGraph.cycleLengths` / `SimpleGraph.oddCycleLengths` match [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean) verbatim.
  - Note 1: `Erdos883.threshold` in `Erdos883/Defs.lean` is a local helper abbreviation used inside internal proof modules only; the top-level theorem statements `erdos_883.parts.i` and `erdos_883.parts.ii` spell out `n / 2 + n / 3 - n / 6` directly.
  - Note 2: Upstream `883.lean` wraps `erdos_883.parts.ii` in `open scoped Classical in`; omitting it does not alter the elaborated `pp.all` type (no `Decidable`, `DecidableEq`, or `Fintype` instance appears in the type).
- **Toolchain & pinned dependencies:** `leanprover/lean4:v4.33.1`, Mathlib pinned at `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`) in `lakefile.toml` and `lake-manifest.json`.
- **Axioms:** Both top-level theorems depend **strictly** on the standard classical Lean foundations `{propext, Classical.choice, Quot.sound}` — **zero `sorryAx`, zero custom axioms, zero `native_decide` / `bv_decide` / `Lean.ofReduceBool`**.
- **Pure-kernel reductions:** Every finite computational check in the proof runs inside the Lean 4 kernel via `decide` (zero external SAT/LRAT certificates, zero `native_decide`).

## Architecture

| Module | Coverage / Role |
| --- | --- |
| `Erdos883/Defs.lean` | Verbatim upstream definitions (`SimpleGraph.cycleLengths`, `SimpleGraph.oddCycleLengths`, `Erdos883.coprimeGraph`) plus local helper `Erdos883.threshold`. |
| `Erdos883/Legendre.lean` | Legendre coprime counts, discrepancy error, `rho`, Jentges's `wt` and `adjusted_product_bound`, Quadratic-Bonferroni weight `quadBonfWeight` and `quad_bonferroni_pair_bound`, binary-tree discrepancy checker spec. |
| `Erdos883/PeriodBound.lean` | Pure-kernel `decide` proof of exact discrepancy `D_Q = 3551/1001` for `Q5 = {3, 5, 7, 11, 13}` (`P = 30,030`) and all 32 subsets `S ⊆ Q5`, yielding `quad_bonferroni_pair_bound_Q5`. |
| `Erdos883/OrderedHall.lean` | Ordered Hall matching theorem, skeleton + connector odd-cycle construction, `odd_cycle_of_exact_rank`, and `odd_cycle_of_G_GA_overlap`. |
| `Erdos883/SmallRange.lean` | Part (i) for `1 ≤ n ≤ 255`: vacuous for `n ≤ 5`; 12-block Exact-Rank Ordered Hall via pure-kernel `decide` for `6 ≤ n ≤ 255` (eliminating all 99 SAT/LRAT proofs). |
| `Erdos883/MidRange*.lean` | Part (i) for `256 ≤ n ≤ 5,000`: Quadratic-Bonferroni weights on `Q5` + pure-kernel histogram verification of `odd_cycle_of_G_GA_overlap`. |
| `Erdos883/AnalyticMid*.lean` | Part (i) for `5,000 ≤ n ≤ 10^9`: 32-class exact minimal-divisor bounds (`5,000 ≤ n ≤ 50,000`) and zero-`C(s)` Rankin bounds (`50,000 ≤ n ≤ 10^9`). |
| `Erdos883/AnalyticTail*.lean` | Part (i) for `n ≥ 10^9` to `∞`: Jentges's `adjusted_product_bound`, primorial continuation (`A0`), zero-error 4th-moment Rankin (`Low A1`), and zero-`C(s)` `Q5` Rankin (`High A1`, `A2`). |
| `Erdos883/Part2.lean` | Part (ii) (`erdos_883_part_ii`): elementary Prime-Number-Theorem-free formalization via minimum-degree Kővári–Sós–Turán, unified `k`-th moment Rankin bounds, and even-side Markov filtering. |
| `Erdos883/Main.lean` | Combines all ranges into verbatim `Erdos883.erdos_883.parts.i` and `Erdos883.erdos_883.parts.ii`. |
| `Erdos883.lean` | Root library entry point re-exporting `Erdos883.Main`. |

## Reproducing the Verification

```bash
lake exe cache get
lake build
lake env lean --stdin <<'EOF'
import Erdos883.Main
set_option pp.all true in #check @Erdos883.erdos_883.parts.i
#print axioms Erdos883.erdos_883.parts.i
set_option pp.all true in #check @Erdos883.erdos_883.parts.ii
#print axioms Erdos883.erdos_883.parts.ii
EOF
lake env leanchecker Erdos883.Main
```

## Attribution

See [`AUTHORS.md`](AUTHORS.md) for full mathematical solver and Lean formalization attribution. This repository claims **Lean Formalizer** credit only; mathematical authorship of the problem and underlying proofs belongs to P. Erdős and G. N. Sárközy ([ErSa97](https://doi.org/10.37236/1323)), G. N. Sárközy ([Sa99](https://doi.org/10.1016/S0012-365X(98)00359-8)), Cecil Jentges (`TheJustinSunPrize/awards` [PR #5021](https://github.com/TheJustinSunPrize/awards/pull/5021)), and Donald Della Pietra.

# Authors & Attribution

## Lean 4 Formalization (Justin Sun Prize — Lean Formalizer Track)

- **Chris Hamilton** — Complete Lean 4 formalization of Erdős Problem #883 (`JSP-000734`, both Part (i) and Part (ii)), including the pure-kernel reduction replacing SAT/LRAT proofs and 7-prime period scans with Exact-Rank Ordered Hall (`n ≤ 255`), 5-prime `Q5 = {3, 5, 7, 11, 13}` discrepancy bounds, Quadratic-Bonferroni weights, zero-`C(s)` Rankin bounds, and an elementary Prime-Number-Theorem-free formalization of Part (ii). AI-assisted formalization and verification performed with Gemini 4 Neon, OpenAI Codex (GPT-6.2 Astra), and Anthropic Claude (Fable 5.2 / Opus 5.5).

## Mathematical Proof Attribution (Solver Track — Credited Separately)

This repository claims **Lean Formalizer credit only** for `JSP-000734`. Mathematical authorship of the underlying problem and proof methods belongs to:

- **Paul Erdős and Gábor N. Sárközy** [ErSa97]: *"On cycles in the coprime graph of integers"*, Electron. J. Combin. 4 (1997), Research Paper 8 — original problem statement (Parts (i) and (ii)) and threshold proof for triangles and small odd cycles.
- **Gábor N. Sárközy** [Sa99]: *"Complete tripartite subgraphs in the coprime graph of integers"*, Discrete Math. 202 (1999), 227–238 — proof of Part (ii) (complete `(1, l, l)` tripartite subgraphs for sufficiently large `n`).
- **Cecil Jentges** (2026, `TheJustinSunPrize/awards` PR #5021): *"All odd cycles up to `n/3 + 1` in coprime graphs above the Erdős–Sárközy threshold"* — ordered Hall / connector framework, `G`/`G_A` overlap mechanism, adjusted Legendre product weight `wt_x`, and complete mathematical resolution of Part (i).
- **Donald Della Pietra** [DP26]: independent mathematical work on Erdős Problem #883 Part (i).
- **Google DeepMind Formal Conjectures** (`FormalConjectures/ErdosProblems/883.lean`): canonical Lean 4 problem statements (`erdos_883.parts.i`, `erdos_883.parts.ii`, `coprimeGraph`, `cycleLengths`, `oddCycleLengths`), matched verbatim here.

# P21481 · Lean 4
Partial formalization of [A singular Monge–Ampère equation and the center-outward median](https://doi.org/10.5281/zenodo.25606870), v4. All four main theorems remain open. See ROADMAP.md. Run lake build with Lean 4.34.1.

## Verified steps
- P21481.local_rates (namespace P21481, file Local.lean). For a normalized potential, a power bound on all small conjugate sections gives the two pointwise bounds of introduction.tex, eq:localrate, at slopes with norm product at most the height cutoff. Deriving the section bound from the measure comparison remains open.
- Source archive SHA-256 d9196e06c70c01383e54853d45eb64296fa999d3eb3ad03efc15304085d8c20d. Lean proofs developed with Codex.

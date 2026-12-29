# Uncompiled proof drafts for Zenodo v4

These files are outside the default target. They have not been verified by Lean. No statement in Claims.md is closed by this branch.

- Comparison.lean concerns the last paragraph of sections/compression.tex. A minimum on the compact closure lies in the open comparison region. The restriction lemma extends the resulting local slope to the entire domain. Affine pullback and translation invariance then give a comparison of the two slope-image volumes.
- AxisCounts.lean concerns the last inequalities in sections/compression.tex and sections/long-axes.tex. The geometric bounds are inputs. They require a uniform positive compression constant and a cap comparison for every sufficiently large height.

After building the base project, check both files separately with `lake env lean Drafts/Comparison.lean` and `lake env lean Drafts/AxisCounts.lean`. The determinant, polar density, shear construction and cap geometry still require proofs. Only reviewed and successfully checked declarations belong in the main library.

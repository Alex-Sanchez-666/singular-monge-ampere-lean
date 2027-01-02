# Rebuild and statement review

**Phase 1 complete.** The final five modules cover the original ray, the penalty, its Hessian, exterior mass and the combined statement. This brings the independent build to 2,136 modules plus the root. We checked the hashes of earlier sources and compiled modules before rebuilding the root. The [2,835 theorem and lemma reports](phase1-axioms.txt) contain only standard axioms. The [71 signatures](phase1-types.txt) reproduce all 66 entries below byte for byte and add five statements from the continuation remark. [Current checksums](phase1.sha256) cover all Lean sources, the toolchain, dependency configuration and both final reports.

## Earlier checkpoints

**Continuation update.** Two further modules bring the count to 2,131. The extended root and [2,827 declaration reports](remark-axioms.txt) passed. See the [checksums](remark.sha256) and [mathematical argument](../REVIEW.md#continuation-of-the-potential).

**Thin-cylinder update.** Six new modules were compiled against the verified build below. After rechecking the original source and object hashes, the extended root passed with 2,129 modules and [2,823 axiom reports](thin-axioms.txt). See the [then-current checksums](thin.sha256) and [proof outline](../REVIEW.md#why-does-doubling-fail).

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Mathematical comparison](../REVIEW.md) · [Statement index](../CORRESPONDENCE.md)

The [checked revision](https://github.com/Alex-Sanchez-666/singular-monge-ampere-lean/commit/c11c39fa3eb34a6219c597a86afce5de74b5b0f9) includes the global modes lemma and the growth classification in dimension three.

| Check | Result |
|---|---|
| Project compilation | 2,123 modules and the root, with no diagnostics |
| [Declaration dependencies](step12-axioms.txt) | 2,815 theorem and lemma reports. Each lists only propext, Classical.choice and Quot.sound |
| [Lean types](step12-types.txt) | 66 distinct proof entries in the order of the index |
| [Source and report hashes](step12.sha256) | All Lean files, toolchain, dependency configuration and both reports |
| [Negative tests](../scripts/test_correspondence.py) | 12 mutations rejected, including a weakened quantifier in an imported definition |

## What was rebuilt?

Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52) used Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The project output directory started empty. The search path included only that directory, the SDK and external dependency libraries. The dependency cache was reused. Compilation resumed across 19 batches with source and output hashes for every accepted project module.

After 1,905 modules the two new files and their root imports were added. All previously compiled sources had unchanged hashes. The root was compiled last. The audit checked all source and output hashes again, then used the new root for the axiom and type queries. The checks did not use a separate kernel replay tool.

## Reproduction

From a fresh checkout with the pinned toolchain, run the following commands. The final two expect an unpacked arXiv source tree containing main.tex and sections/.

```sh
sha256sum -c verification/phase1.sha256
lake exe cache get
python3 scripts/audit.py
python3 scripts/correspondence.py /path/to/paper
python3 scripts/test_correspondence.py /path/to/paper
```

To regenerate the type report after building, run this in the project root.

```sh
python3 -B - <<'PY' | lake env lean --stdin
import sys
sys.path.insert(0, "scripts")
import correspondence as c
print("import P21481")
for row in c.ENTRIES:
    for name in row.split()[1:]:
        print("#check @P21481." + name)
for name in ("normalized_cut_mass", "cut_density_mass", "exposed_cut_growth",
             "exterior_hessian", "ray_continuation"):
    print("#check @P21481." + name)
PY
```

The [literature assumptions](../GUIDE.md#what-is-assumed) appear as theorem parameters. The axiom check does not certify those inputs or the equivalence of the formal and informal statements. The [numbered remark and thin-cylinder example](../REVIEW.md#additional-arguments) remain separate from the 39 results.

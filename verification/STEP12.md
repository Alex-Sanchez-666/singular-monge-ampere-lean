# Phase 1 verification

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Overview](../README.md) · [Statement index](../CORRESPONDENCE.md) · [Reproduction](#reproduction)

The [verified Lean revision](https://github.com/Alex-Sanchez-666/singular-monge-ampere-lean/tree/5ca797fa8d2dac74207ceda9806f63c49b5639c3) covers the paper’s new results under the [listed literature hypotheses](../GUIDE.md#what-is-assumed). The independent checks below left the Lean sources unchanged.

| Evidence | What was checked |
|---|---|
| [Build manifest](phase1.sha256) | 2,136 modules and the root, Lean 4.34.1, Mathlib revision in `lakefile.toml` and the two final reports |
| [Dependency report](phase1-axioms.txt) | All 2,835 theorem and lemma entries use only `propext`, `Classical.choice` and `Quot.sound` |
| [Signatures](phase1-types.txt) | 66 proof entries for 39 results plus [five statements about continuation](phase1-types.txt#L1574) |
| [Manuscript comparison](../REVIEW.md) | Hypotheses, quantifier order, dimensions, endpoint cases and additional examples |

## Independent checks

On 2027-01-02 three AI reviewers separately examined the following parts of the formalization. They found no missing conclusion or circular assumption in the items sampled.

1. **The four introductory theorems.** The [local estimate](../P21481/Reduction.lean#L20) covers every supporting slope. The section estimate mentioned in the earlier reduction is discharged in the [long-axis proof](../P21481/LongAxes.lean#L71). The [range statement](../P21481/RangeTopology.lean#L14) distinguishes interior and boundary medians.
2. **Analysis and external inputs.** The [growth threshold](../P21481/Liouville.lean#L17) precedes the density scale, error and solution. Profile convergence concerns the exact equation. The [projected limit](../P21481/ProjectedViewLaw.lean#L19) supplies the input for the projected equation. The [vector estimate](../P21481/VectorVarianceLemma.lean#L15) takes scalar Brascamp–Lieb as a hypothesis.
3. **Coverage and reproducibility.** The reviewer checked the source inventory, checksums and saved dependency report, including the [thin-cylinder example](../P21481/ThinExample.lean#L12) and the [ray continuation theorem](../P21481/RayContinuation.lean#L11). The latter assumes Rockafellar’s sum rule and proves the change in exterior mass and divergence of normalized cut masses.

A separate Lean run verified the saved module hashes, rebuilt the root using those compiled modules and regenerated both final reports. Both matched the published files byte for byte. This run reused the independently built modules. The reviewers sampled mathematical statements and did not independently rederive every cited input or inspect every proof line.

## Reproduction

From a fresh checkout with the pinned toolchain, run the following commands. The final two expect an unpacked arXiv source tree containing main.tex and sections/.

```sh
sha256sum -c verification/phase1.sha256
lake exe cache get
python3 scripts/audit.py
python3 scripts/correspondence.py /path/to/paper
python3 scripts/test_correspondence.py /path/to/paper
```

The default [audit script](../scripts/audit.py) runs `lake build P21481`, generates fresh `#print axioms` queries and checks their output. For a quick check of the published report without running Lean, use `python3 scripts/audit.py --report verification/phase1-axioms.txt` together with the checksum command above.

The [index tests](../scripts/test_correspondence.py) rejected 14 deliberately changed inputs, including a weakened quantifier, an altered remark, a missing signature, a cycle of imports and a custom axiom. Changes are detected by matching the checked sources and declarations. This does not establish semantic equivalence.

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
for name in c.EXTRAS:
    print("#check @P21481." + name)
PY
```

The [literature assumptions](../GUIDE.md#what-is-assumed) appear as theorem parameters. The axiom check does not certify those inputs or the equivalence of the formal and informal statements. The [numbered remark and thin-cylinder example](../REVIEW.md#additional-arguments) remain separate from the 39 results.

<details>
<summary>Earlier build checkpoints and toolchain details</summary>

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

</details>

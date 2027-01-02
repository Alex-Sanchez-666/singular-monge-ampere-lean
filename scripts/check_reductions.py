"""Compare the 33 phase 2 declarations with their phase 1 sources."""
from pathlib import Path
import re
import sys

REMOVED = {
    'ContactSum': ['(rock : ContactSum X u)', 'ContactSum X u →',
        '(rock : ContactSum (rayDomain e a) (supportConjugate (rayDomain e a) (rayH e a)))'],
    'AlexandrovZeroComparison': ['(cmp : AlexandrovZeroComparison μ)',
        '(hcmp : AlexandrovZeroComparison (volume : Measure E))'],
    'EntireAlexandrovMeasure': ['(ma : EntireAlexandrovMeasure μ)'],
    'AlexandrovWeakContinuity': ['(hw : AlexandrovWeakContinuity (volume : Measure E))'],
    'BallAlexandrovStability': ['(hst : BallAlexandrovStability (volume : Measure E))'],
    'AlexandrovExpansion': [
        '(alex : AlexandrovExpansion μ)',
        '(alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))',
        '(ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))',
        '(alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))'],
    'OpenBrunnMinkowski': [
        "(bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))",
        "(bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))"],
    'SphericalHarmonicSeparation': ['(spec : SphericalHarmonicSeparation E)'],
    'OffOrigin': ['(figalli : ∀ x ∈ ball (0:E) 1, x ≠ 0 → DifferentiableAt ℝ u x)'],
    'ScalarBrascampLieb': [
        '(bl : ScalarBrascampLieb μ)',
        '(be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))',
        '(bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))',
        '(bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))'],
    'AlexandrovDirichlet': [
        '(dir : AlexandrovDirichlet μ)',
        '(hdir : AlexandrovDirichlet (volume : Measure E))'],
    'InteriorSchauderHalf': ['(sch : InteriorSchauderHalf E)']
}

def declarations(paths):
    for path in paths:
        for name, body in re.findall(r'^theorem ([\w.]+)\b(.*?):= by', path.read_text(), re.M | re.S):
            yield name, body

def check(directory):
    by_name = dict(declarations(Path("P21481").glob("*.lean")))
    rows = re.findall(r'^\| \[([\w.]+)\]\(verification/phase1-types.txt#L\d+\) \| (.*?) \|',
                      Path('PHASE2.md').read_text(), re.M)
    assert len(rows) == 71
    counts = dict.fromkeys(REMOVED, 0)
    changed = 0
    if directory:
        by_name.update(declarations(Path(directory).glob("*.lean")))
    for name, deps in rows:
        keys = set(deps.split(', ')).intersection(REMOVED)
        # This implication uses the modulus already present in the signature.
        if 'InteriorSchauderModulus' not in deps.split(', '):
            keys.discard('InteriorSchauderHalf')
        if not keys:
            continue
        original = by_name[name]
        for key in keys:
            patterns = [s for s in REMOVED[key] if s in original]
            assert patterns and (len(patterns) == 1 or key in ('AlexandrovExpansion', 'OpenBrunnMinkowski', 'ScalarBrascampLieb')), name
            for pattern in patterns:
                assert original.count(pattern) == 1
                original = original.replace(pattern, '')
            assert key not in original, name
            counts[key] += 1
        suffix = '_proved'
        if name in ('median_contrast', 'cylinder_of_liouville', 'realize_fast', 'realize_fast_density'):
            suffix = '_intrinsic'
        if 'AlexandrovExpansion' in keys:
            suffix = '_expanded'
        if 'OpenBrunnMinkowski' in keys:
            suffix = '_brunn'
        if 'SphericalHarmonicSeparation' in keys:
            suffix = '_spherical'
        if 'ScalarBrascampLieb' in keys:
            suffix = '_variance'
        if 'AlexandrovDirichlet' in keys:
            suffix = '_dirichlet'
        if 'InteriorSchauderHalf' in keys:
            suffix = '_schauder'
        target = name + suffix
        new = by_name.get(target)
        assert original.split() == new.split(), name
        changed += 1
    assert changed == 33 and list(counts.values()) == [13, 14, 1, 3, 2, 18, 17, 13, 1, 19, 14, 11]
    print(f'{changed} explicit declarations matched after removing {counts}')

if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else None)

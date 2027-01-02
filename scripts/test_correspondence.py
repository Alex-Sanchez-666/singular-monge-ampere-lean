"""Exercise the index against independent in-memory source mutations."""
from pathlib import Path
from unittest.mock import patch
from graphlib import CycleError
import argparse
import correspondence as c
from audit import require, check_report


def run(paper):
    baseline = c.REPORT.read_text()
    require(c.render(paper) == baseline, "baseline mismatch")
    original = Path.read_bytes

    def reject(label, path, old, new, reason):
        source = original(path).decode()
        require(old in source, f"stale test fixture for {label}")
        copy = source.replace(old, new, 1).encode()

        def read_bytes(p):
            return copy if p == path else original(p)

        def read_text(p, *args, **kwargs):
            return read_bytes(p).decode()

        with patch.object(Path, "read_bytes", read_bytes), patch.object(Path, "read_text", read_text):
            try:
                require(c.render(paper) == baseline, "index mismatch")
            except (ValueError, CycleError) as error:
                require(reason in str(error), f"{label} unexpected failure {error}")
                print("rejected", label)
                return
        raise AssertionError(f"accepted {label}")

    reject("weaker quantifier inside LocalRegularity", Path("P21481/Reduction.lean"),
           "∀ y ∈ slopes D u x, ‖y - m‖", "∃ y ∈ slopes D u x, ‖y - m‖", "index mismatch")
    reject("declaration kind", Path("P21481/LongAxes.lean"),
           "theorem local_regularity", "lemma local_regularity", "index mismatch")
    reject("moved declaration", Path("P21481/LongAxes.lean"),
           "theorem local_regularity", "\ntheorem local_regularity", "index mismatch")
    reject("missing inventory row", Path("Claims.md"), "| introduction.tex 70 |", "", "statement count")
    reject("wrong source line", Path("Claims.md"), "introduction.tex 70", "introduction.tex 71", "th:local")
    reject("duplicate label", paper / "sections/introduction.tex", "th:local}", "th:unique}", "duplicate label")
    reject("omitted module", Path("P21481.lean"), "import P21481.LongAxes\n", "", "root import mismatch")
    reject("import cycle", Path("P21481/LongAxes.lean"), "import ", "import P21481\nimport ", "cycle")
    reject("missing continuation signature", Path("verification/phase1-types.txt"),
           "@P21481.ray_continuation", "@P21481.missing", "unexpected Lean type report")
    reject("stale growth application", Path("verification/phase2-types.txt"),
           "@P21481.liouville_linear", "@P21481.missing", "missing latest reduction")
    reject("missing first ball reduction", Path("verification/phase2-types.txt"),
           "@P21481.ball_lemma_expanded", "@P21481.missing", "missing earlier applications")
    reject("missing spherical modes", Path("verification/phase2-types.txt"),
           "@P21481.modes_global_spherical", "@P21481.missing", "missing strengthened signature")
    reject("missing explicit scalar signature", Path("verification/phase2-types.txt"),
           "P21481.bm_combine :", "P21481.missing :", "incomplete phase 2 signature report")
    reject("missing transport uniqueness", Path("verification/phase2-types.txt"),
           "@P21481.rank_data_unique", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing transport approximation", Path("verification/phase2-types.txt"),
           "@P21481.rank_transport_approximation", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing moment-free existence", Path("verification/phase2-types.txt"),
           "@P21481.rank_transport_exists_unique", "@P21481.missing", "incomplete phase 2 signature report")
    reject("weakened contrast threshold", Path("P21481/TangentFromLaw.lean"),
           "∃ e > (0:ℝ), ∃ C > (0:ℝ)", "∃ e ≥ (0:ℝ), ∃ C > (0:ℝ)",
           "changed law application median_contrast_from_law")
    reject("missing local variance step", Path("verification/phase2-types.txt"),
           "@P21481.bl_variance_of_gap_limit", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing vector variance", Path("verification/phase2-types.txt"),
           "@P21481.vector_variance_lemma_variance", "@P21481.missing", "missing strengthened signature")
    reject("weakened variance threshold", Path("P21481/TangentBL.lean"),
           "∃ e > (0:ℝ), ∃ C > (0:ℝ)", "∃ e ≥ (0:ℝ), ∃ C > (0:ℝ)",
           "changed law application median_contrast_variance_from_law")
    reject("missing Euler equation", Path("verification/phase2-types.txt"),
           "@P21481.dir_euler_measure", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing Dirichlet proof", Path("verification/phase2-types.txt"),
           "@P21481.alexandrov_dirichlet_proved", "@P21481.missing", "incomplete phase 2 signature report")
    reject("weakened Dirichlet threshold", Path("P21481/TangentDirichlet.lean"),
           "∃ e > (0:ℝ), ∃ C > (0:ℝ)", "∃ e ≥ (0:ℝ), ∃ C > (0:ℝ)",
           "changed law application median_contrast_dirichlet_from_law")
    reject("missing scale implication", Path("verification/phase2-types.txt"),
           "@P21481.schauder_half_of_modulus", "@P21481.missing", "incomplete phase 2 signature report")
    reject("weakened Schauder threshold", Path("P21481/TangentSchauder.lean"),
           "∃ e > (0:ℝ), ∃ C > (0:ℝ)", "∃ e ≥ (0:ℝ), ∃ C > (0:ℝ)",
           "changed law application median_contrast_schauder_from_law")
    reject("missing kernel reduction", Path("verification/phase2-types.txt"),
           "@P21481.schauder_estimates_of_kernel", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing oscillation argument", Path("verification/phase2-types.txt"),
           "@P21481.schauder_pair_absorb", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing frozen metric", Path("verification/phase2-types.txt"),
           "@P21481.schMetric_exists", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing trace identity", Path("verification/phase2-types.txt"),
           "@P21481.schMatrix_trace", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing kernel family", Path("verification/phase2-types.txt"),
           "@P21481.schKernel_family", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing mass bound", Path("verification/phase2-types.txt"),
           "@P21481.schProfile_mass", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing kernel comparison", Path("verification/phase2-types.txt"),
           "@P21481.schKernel_pair", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing frozen reduction", Path("verification/phase2-types.txt"),
           "@P21481.schKernel_of_frozen", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing Hessian average", Path("verification/phase2-types.txt"),
           "@P21481.schFrozen_average", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing derivative reduction", Path("verification/phase2-types.txt"),
           "@P21481.schEstimates_of_derivative", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing differentiated kernel bound", Path("verification/phase2-types.txt"),
           "@P21481.schRadius_bound", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing Hessian exchange", Path("verification/phase2-types.txt"),
           "@P21481.schCross_transfer", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing Schauder proof", Path("verification/phase2-types.txt"),
           "P21481.interior_schauder_proved", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing integral derivative", Path("verification/phase2-types.txt"),
           "@P21481.schRadius_diff", "@P21481.missing", "incomplete phase 2 signature report")
    reject("weakened linear estimate application", Path("P21481/TangentLinearEstimates.lean"),
           "∃ e > (0:ℝ), ∃ C > (0:ℝ)", "∃ e ≥ (0:ℝ), ∃ C > (0:ℝ)",
           "changed law application median_contrast_linear_from_law")
    reject("missing local section", Path("verification/phase2-types.txt"),
           "@P21481.strict_local_section", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing strict reduction", Path("verification/phase2-types.txt"),
           "@P21481.section_to_strict", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing interior bounds", Path("verification/phase2-types.txt"),
           "@P21481.section_uniform_bounds", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing section compactness", Path("verification/phase2-types.txt"),
           "@P21481.section_compactness", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing limit mass bounds", Path("verification/phase2-types.txt"),
           "@P21481.section_compactness_mass", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing strict compactness", Path("verification/phase2-types.txt"),
           "@P21481.section_strict_compactness", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing uniform sections", Path("verification/phase2-types.txt"),
           "@P21481.section_uniform_cut", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing volume estimate", Path("verification/phase2-types.txt"),
           "@P21481.section_uniform_volume", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing blow-up limit", Path("verification/phase2-types.txt"),
           "@P21481.section_constant_blowup", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing successive replacements", Path("verification/phase2-types.txt"),
           "@P21481.section_frozen_differences", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing common chart", Path("verification/phase2-types.txt"),
           "@P21481.section_normalized_replacements", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing second quotients", Path("verification/phase2-types.txt"),
           "@P21481.section_summable_quotients", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing conditional Hessian limit", Path("verification/phase2-types.txt"),
           "@P21481.section_replacement_limit", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing scaled limit", Path("verification/phase2-types.txt"),
           "@P21481.section_scaled_limit", "@P21481.missing", "incomplete phase 2 signature report")
    reject("missing Hessian identification", Path("verification/phase2-types.txt"),
           "@P21481.section_hessian_limit", "@P21481.missing", "incomplete phase 2 signature report")
    reject("altered continuation remark", paper / "sections/range.tex",
           "Why the continuation matters", "Changed remark", "index mismatch")
    name = "P21481.local_regularity"
    good = f"'{name}' depends on axioms: [propext]"
    check_report([name], good)
    for label, report in [("missing dependency row", ""), ("duplicate dependency row", good+"\n"+good),
                          ("placeholder dependency", good.replace("propext", "sorryAx")),
                          ("custom axiom", good.replace("propext", "P21481.assumption"))]:
        try:
            check_report([name], report)
        except ValueError:
            print("rejected", label)
            continue
        raise AssertionError(f"accepted {label}")
    require(c.render(paper) == baseline, "baseline changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=Path)
    run(parser.parse_args().paper)

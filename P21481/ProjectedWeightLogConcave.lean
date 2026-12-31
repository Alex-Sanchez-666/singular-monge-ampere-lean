import P21481.LogConcaveOfRoot
import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Pointwise

theorem projected_weight_log_concave {D : Set E} {w : E → ℝ≥0∞} {k d : ℕ}
    (hd : k ≤ d) (hD : Convex ℝ D) (hw : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hroot : k < d → ConcaveOn ℝ D (fun x => (w x).toReal ^ ((d-k:ℕ):ℝ)⁻¹))
    (hconst : k = d → ∃ r, ∀ x ∈ D, w x = r) :
    ConcaveOn ℝ D (fun x => Real.log (w x).toReal) := by
  rcases hd.eq_or_lt with he | hl
  · obtain ⟨r,hr⟩ := hconst he
    refine ⟨hD,?_⟩
    intro x hx y hy a b ha hb hab
    dsimp only
    rw [hr _ (hD hx hy ha hb hab),hr x hx,hr y hy,← add_smul,hab,one_smul]
  exact log_concave_of_root (Nat.sub_pos_of_lt hl) hw (hroot hl)

end P21481

import P21481.ZeroBoundaryConvex
import P21481.SlopeImageHeightMul
import P21481.ReplacementError
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem dirichlet_replacement_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (cmp : AlexandrovZeroComparison μ)
    {S : Set E} (ho : IsOpen S) (hb : Bornology.IsBounded S) (hn : S.Nonempty)
    {u v : E → ℝ} (hu : ZeroBoundaryConvex S u) (hv : ZeroBoundaryConvex S v)
    {ε B : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/2) (hB : 0 ≤ B) (hlo : ∀ x ∈ S, -B ≤ u x)
    (hm : ∀ A ⊆ S, MeasurableSet A →
      ENNReal.ofReal (1-ε) * μ (slopeImage S v A) ≤ μ (slopeImage S u A) ∧
      μ (slopeImage S u A) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage S v A)) :
    ∀ x ∈ S, |u x - v x| ≤ 2*ε*B := by
  have h := replacement_scale_bounds he hs (show 0 < Module.finrank ℝ E from Module.finrank_pos)
  intro x hx
  refine replacement_error he hs hB (hlo x hx) ?_ ?_
  · refine cmp S ho hb hn hu.1.1 u _ hu (hv.mul (show 0 ≤ 1+ε by linarith)) ?_ x hx
    intro A hA hme
    rw [slope_image_height_mass μ S A v (show 0 < 1+ε by linarith)]
    exact (hm A hA hme).2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h.2) bot_le)
  · refine cmp S ho hb hn hu.1.1 _ u (hv.mul (show 0 ≤ 1-ε by linarith)) hu ?_ x hx
    intro A hA hme
    rw [slope_image_height_mass μ S A v (show 0 < 1-ε by linarith)]
    exact le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h.1) bot_le) (hm A hA hme).1

end P21481

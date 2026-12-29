import P21481.BlowupLimits
import P21481.AxisNorm
import P21481.Sections
open Set Metric Filter Topology
open scoped RealInnerProductSpace
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)

theorem scaled_section_radius (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    {v : ℝ} (hv : 1 ≤ v) (n : ℕ) {y : E}
    (hy : y ∈ (q.L n) ⁻¹' sectionAt (closedBall (0:E) q.R) u (v*q.t n)) :
    ‖y‖ ≤ v*(2*d) := by
  obtain ⟨z,hz,h⟩ := mem_smul_set.mp (sectionAt_subset_smul hn hv
    (show q.L n y ∈ sectionAt _ _ (v*q.t n) from hy))
  let w := (q.L n).symm z
  have hw : w ∈ closedBall (q.a n) (d:ℝ) := by
    apply q.outerBall n
    change q.L n ((q.L n).symm z) ∈ sectionAt (closedBall (0:E) q.R) u (q.t n)
    rwa [LinearEquiv.apply_symm_apply]
  have H : dist w (q.a n) ≤ d := mem_closedBall.mp hw
  have he : y = v • w := by
    apply (q.L n).injective
    rw [map_smul,show q.L n w = z from (q.L n).apply_symm_apply z,h]
  rw [he,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hv)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hv)
  rw [← dist_zero_right]
  linarith [dist_triangle w (q.a n) 0,show dist (q.a n) 0 ≤ d by rw [dist_zero_right]; exact q.center n]
end P21481

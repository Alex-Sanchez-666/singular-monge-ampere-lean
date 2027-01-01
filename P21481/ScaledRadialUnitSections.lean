import P21481.ModelRadialSections
import P21481.NormalizeDensity
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [Nontrivial E]

omit [FiniteDimensional ℝ E] in
theorem scaled_radial_unit_sections {d : ℕ} (hd : 0 < d) {ω b : ℝ} (ho : 0 < ω) (hb : 0 < b)
    (hu : diam (sectionAt univ (b • modelRadial (E:=E) d ω) 1) = 1) :
    ∀ v > 0, sectionAt univ (b • modelRadial (E:=E) d ω) v =
      closedBall 0 ((1/2) * v^((d:ℝ)+1)⁻¹) := by
  let a := ((d:ℝ)+1)⁻¹
  let R := b * ((((d:ℝ)+1)/ω)^a / b^a)
  have hr : 0 < R := by unfold R; positivity
  have he (v : ℝ) (hv : 0 < v) : sectionAt univ (b • modelRadial (E:=E) d ω) v =
      closedBall 0 (R * v^a) := by
    rw [scaled_section hb,(model_radial_sections hd ho).2.2.2 _ (div_pos hv hb),
      _root_.smul_closedBall _ _ (by positivity),smul_zero,Real.norm_of_nonneg hb.le,
      Real.div_rpow hv.le hb.le]
    unfold R a
    congr 1
    ring
  rw [he 1 one_pos,Real.one_rpow,mul_one,diam_closedBall_eq _ hr.le] at hu
  intro v hv
  rw [he v hv,show R = 1/2 by linarith]

end P21481

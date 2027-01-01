import P21481.PhysicalChart
import P21481.TailDiagonal
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

omit [FiniteDimensional ℝ E] in
theorem physical_chart_rebase {A B : C(Ioi (0:ℝ), NonemptyCompacts E)}
    {f : E → ℝ} {t : ℝ} (h : Ioi (0:ℝ)) (ha : PhysicalChart f t A)
    (hb : PhysicalChart f (t*h.val) B) (v : Ioi (0:ℝ)) :
    (B v : Set E) = (diam (A h : Set E))⁻¹ •
      (A ⟨h.val*v.val,mul_pos (show 0 < h.val from h.property) (show 0 < v.val from v.property)⟩ : Set E) := by
  have hp := ha.2.2.1 t ha.1
  rw [hb.2.2.2,ha.2.2.2,ha.2.2.2,diam_smul₀,
    Real.norm_of_nonneg (inv_pos.mpr hp).le,smul_smul]
  dsimp only
  rw [mul_inv_rev,inv_inv,mul_assoc _ _ (diam (sectionAt univ f t))⁻¹,
    mul_inv_cancel₀ hp.ne',mul_one,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem scaled_body_limit {A : ℕ → NonemptyCompacts E} {B : NonemptyCompacts E}
    {a : ℕ → ℝ} {b : ℝ} (hA : Tendsto A atTop (𝓝 B)) (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => bodyImage (a n • ContinuousLinearMap.id ℝ E) (A n)) atTop
      (𝓝 (bodyImage (b • ContinuousLinearMap.id ℝ E) B)) :=
  (bodyImage_continuous.tendsto _).comp ((ha.smul_const (ContinuousLinearMap.id ℝ E)).prodMk_nhds hA)

end P21481

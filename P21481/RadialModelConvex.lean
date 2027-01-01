import P21481.ModelRadialMass
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem radial_model_convex (d : ℕ) {ω : ℝ} (hw : 0 < ω) :
    ConvexOn ℝ univ (modelRadial d ω : E → ℝ) := by
  let p : ℝ := 1 + (d:ℝ)⁻¹
  have hp : 1 ≤ p := by unfold p; exact le_add_of_nonneg_right (by positivity)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := (convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg x))
    (mem_Ici.mpr (norm_nonneg y)) ha hb hab
  have hle : ‖a • x + b • y‖ ≤ a • ‖x‖ + b • ‖y‖ := by
    simpa [norm_smul,abs_of_nonneg ha,abs_of_nonneg hb] using norm_add_le (a • x) (b • y)
  have ht := (Real.rpow_le_rpow (norm_nonneg _) hle (by linarith : 0 ≤ p)).trans h
  let c := (1/ω)^((d:ℝ)⁻¹) / p
  have hc : 0 ≤ c := by unfold c p; positivity
  have hu := mul_le_mul_of_nonneg_left ht hc
  simp only [smul_eq_mul,c,p,modelRadial] at hu ⊢
  convert hu using 1 <;> ring

end P21481

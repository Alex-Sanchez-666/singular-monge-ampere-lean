import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Rademacher
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {T : E → E} {S : Set E}

/-- Scale a contraction into the small-error regime of the Jacobian estimate at zero. -/
theorem contraction_image_null (h : LipschitzOnWith 1 T S) (hs : μ S = 0) :
    μ (T '' S) = 0 := by
  obtain ⟨m,hm⟩ := exists_nat_gt |(0 : E →L[ℝ] E).det|
  have hlt : ENNReal.ofReal |(0 : E →L[ℝ] E).det| < ((m : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_lt_coe_iff (abs_nonneg _)]
    exact_mod_cast hm
  obtain ⟨δ,hδ,ha⟩ := ((show ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (addHaar_image_le_mul_of_det_lt μ (0 : E →L[ℝ] E) hlt)).exists
  have hpos : 0 < (δ:ℝ) := by exact_mod_cast (show 0 < δ from hδ)
  let F := fun x => (δ:ℝ) • T x
  have he : ApproximatesLinearOn F (0 : E →L[ℝ] E) S δ := by
    intro x hx y hy
    simp only [F,zero_apply,sub_zero,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using h.dist_le_mul x hx y hy) hpos.le
  have hz := ha S F he
  have him : F '' S = (δ:ℝ) • (T '' S) := by
    change ((fun y : E => (δ:ℝ) • y) ∘ T) '' S = _
    rw [image_comp]
    rfl
  rw [him,μ.addHaar_smul_of_nonneg hpos.le,hs,mul_zero,nonpos_iff_eq_zero,
    mul_eq_zero] at hz
  exact hz.resolve_left (by positivity)
end P21481

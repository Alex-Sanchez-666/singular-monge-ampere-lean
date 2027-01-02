import P21481.SchauderKernel
import P21481.SchauderReduction
open MeasureTheory
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y : E} {s : ℝ} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Error from freezing the coefficient field at the center. -/
theorem schauder_frozen_error {L : E → (E →L[ℝ] E) →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E} {N r M : ℝ} (hn : 0 ≤ N)
    (hl : ‖L x - L y‖ ≤ N * Real.sqrt ‖x-y‖)
    (he : L y (H y) = 0) (hm : ‖H y‖ ≤ M) (hy : y ∈ closedBall x r) :
    |L x (H y)| ≤ N * Real.sqrt r * M := by
  have hs : ‖x-y‖ ≤ r := by rw [← dist_eq_norm,dist_comm]; exact mem_closedBall.mp hy
  have h := (L x - L y).le_opNorm (H y)
  rw [sub_apply,he,sub_zero,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hn))
    hm (norm_nonneg _) (by positivity))

variable [MeasurableSpace E] (μ : Measure E)

/-- Sufficient kernel estimates for the two original Schauder inputs.
The coefficient field and the solution have the same quantifiers as
in the unit estimate. -/
def SchauderKernelEstimates : Prop :=
  ∀ a K N : ℝ, 0 < a → 0 < K → 0 < N → ∃ B > (0:ℝ),
    ∀ (u : E → ℝ) (L : E → (E →L[ℝ] E) →L[ℝ] ℝ), ∀ J ≥ (0:ℝ),
    (∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 u y ∧ |u y| ≤ J ∧
      L y (fderiv ℝ (gradient u) y) = 0 ∧ ‖L y‖ ≤ K ∧
      (∀ v, a*‖v‖^2 ≤ L y ((innerSL ℝ v).smulRight v)) ∧
      ∀ z ∈ ball (0:E) 1, ‖L y - L z‖ ≤ N * Real.sqrt ‖y-z‖) →
    ∃ k, SchauderKernel μ (fderiv ℝ (gradient u)) B J k

theorem schauder_unit_of_kernel (h : SchauderKernelEstimates μ) :
    SchauderUnit E := by
  intro a K N ha hK hN
  obtain ⟨B,hB,he⟩ := h a K N ha hK hN
  obtain ⟨C,hC,hs⟩ := schauder_of_local (E:=E) (show 0 < 2*B by positivity)
  refine ⟨C,hC,?_⟩
  intro u L J hJ hu
  obtain ⟨k,hk⟩ := he u L J hJ hu
  apply hs u J hJ (fun y hy => ⟨(hu y hy).1,(hu y hy).2.1⟩)
  apply schauder_local_of_averages μ hB hJ (k:=k)
  exact schauder_averages_of_kernel μ (fun y hy =>
    ((gradient_c_one (hu y hy).1).fderiv_right (m:=0) (by norm_num)).continuousAt) hk

theorem schauder_estimates_of_kernel (h : SchauderKernelEstimates μ) :
    InteriorSchauderHalf E ∧ InteriorSchauderModulus E :=
  ⟨schauder_half_of_unit (schauder_unit_of_kernel μ h),
    schauder_modulus_of_unit (schauder_unit_of_kernel μ h)⟩
end P21481

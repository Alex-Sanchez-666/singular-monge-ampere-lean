import P21481.LocalDensityOrder
import P21481.LocalInjectionOfDet
import P21481.SmoothSlopeImage
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem hessian_abs_det_of_density (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {V f : E → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D V)
    (hd : ∀ z ∈ D, ContDiffAt ℝ 2 V z)
    (hm : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D V A) =
      ∫⁻ z in A, ENNReal.ofReal (f z) ∂μ)
    {x : E} (hx : x ∈ D) (hf : ContinuousAt f x) (hp : 0 < f x) :
    |(fderiv ℝ (gradient V) x).det| = f x := by
  let F := gradient V
  let J := fderiv ℝ F
  let g := fun z => |(J z).det|
  have h1 : ContDiffAt ℝ 1 F x := gradient_c_one (hd x hx)
  have hg : ContinuousAt g x := (ContinuousLinearMap.continuous_det.continuousAt.comp
    (h1.fderiv_right (m := 0) (by simp)).continuousAt).abs
  have hj (A : Set E) (ha : A ⊆ D) : ∀ z ∈ A, HasFDerivWithinAt F (J z) A z :=
    fun z hz => ((gradient_c_one (hd z (ha hz))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hlo : f x ≤ g x := by
    apply local_density_order μ (ho.mem_nhds hx) hf hg (abs_nonneg _)
    intro A ha hA
    rw [← hm A ha hA,smooth_slope_image ho hc hd ha]
    exact addHaar_image_le_lintegral_abs_det_fderiv μ hA (hj A ha)
  obtain ⟨U,hu,hi⟩ := local_injection_of_det h1 (abs_pos.mp (hp.trans_le hlo))
  refine le_antisymm (local_density_order μ (inter_mem (ho.mem_nhds hx) hu) hg hf hp.le ?_) hlo
  intro A ha hA
  have hsub := ha.trans inter_subset_left
  rw [← hm A hsub hA,smooth_slope_image ho hc hd hsub]
  exact (lintegral_abs_det_fderiv_eq_addHaar_image μ hA (hj A hsub)
    (hi.mono (ha.trans inter_subset_right))).le

end P21481

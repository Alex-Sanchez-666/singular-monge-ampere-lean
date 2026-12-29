import P21481.WeightedSmooth
import P21481.LineJet
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

omit [FiniteDimensional ℝ E] in
theorem weighted_apply {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : E → E →L[ℝ] B} (n : ℕ) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hw : w ∈ W)
    (hg : ContinuousOn g W) (v : E) :
    weightedRadial n g w v = weightedRadial n (fun z => g z v) w := by
  unfold weightedRadial
  rw [ContinuousLinearMap.intervalIntegral_apply (weighted_integrable n hc h0 hw hg)]
  simp only [smul_apply]

theorem angular_line_derivatives (a : ℕ) (ho : IsOpen W) (hc : Convex ℝ W)
    (h0 : 0 ∈ W) (hw : w ∈ W) (hk : ContDiffOn ℝ ∞ k W) (v : E) :
    lineFirst (angularIntegral a k) w v =
      weightedRadial (a-1+1) (fun z => lineFirst k z v) w ∧
    lineSecond (angularIntegral a k) w v =
      weightedRadial (a-1+1+1) (fun z => lineSecond k z v) w := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hk).2
  have hd' := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hd).2
  have he : fderiv ℝ (angularIntegral a k) =ᶠ[𝓝 w] weightedRadial (a-1+1) (fderiv ℝ k) :=
    (ho.eventually_mem hw).mono fun z hz => (weightedRadial_deriv (a-1) ho hc h0 hz hk).fderiv
  unfold lineFirst lineSecond
  rw [he.eq_of_nhds,he.fderiv_eq,(weightedRadial_deriv _ ho hc h0 hw hd).fderiv,
    weighted_apply _ hc h0 hw hd.continuousOn,
    weighted_apply _ hc h0 hw hd'.continuousOn,
    weighted_apply _ hc h0 hw (hd'.continuousOn.clm_apply continuousOn_const)]
  exact ⟨rfl,rfl⟩
end P21481

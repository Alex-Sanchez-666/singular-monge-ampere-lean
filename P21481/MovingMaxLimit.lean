import P21481.ScaledSphereMaximizer
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem moving_max_limit (V : Submodule ℝ E) (hv : 0 < Module.finrank ℝ V)
    {f : E → ℝ} (hf : Continuous f) {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {R t : ℕ → ℝ} (hR : Tendsto R atTop atTop) (ht : ∀ n, 0 < t n)
    {y : ℕ → E} {x : E} (hx : ‖x‖ = 1)
    (hm : ∀ᶠ n in atTop, f (R n • y n) = sphereMaximum f (R n))
    (hl : Tendsto (fun n => f (R n • y n)/t n) atTop (𝓝 (c * ‖V.starProjection x‖^p)))
    (he : ∀ e : E, ‖e‖ = 1 → Tendsto (fun n => f (R n • e)/t n) atTop
      (𝓝 (c * ‖V.starProjection e‖^p))) :
    Tendsto (fun n => sphereMaximum f (R n)/t n) atTop (𝓝 c) := by
  let : Nontrivial V := Module.finrank_pos_iff.mp hv
  obtain ⟨e,hen⟩ := exists_norm_eq V zero_le_one
  have h := he e hen
  rw [V.starProjection_eq_self_iff.mpr e.property,show ‖(e:E)‖ = 1 from hen,
    Real.one_rpow,mul_one] at h
  have hle := le_of_tendsto_of_tendsto h hl (by
    filter_upwards [hm,hR.eventually (eventually_gt_atTop 0)] with n hn hr
    simp only [hn]
    apply div_le_div_of_nonneg_right _ (ht n).le
    apply le_csSup ((isCompact_sphere (0:E) (R n)).bddAbove_image hf.continuousOn)
    exact mem_image_of_mem f (by rw [mem_sphere_zero_iff_norm,norm_smul,
      Real.norm_of_nonneg hr.le,show ‖(e:E)‖ = 1 from hen,mul_one]))
  have heq := le_antisymm hle (mul_le_of_le_one_right hc.le
    (Real.rpow_le_one (norm_nonneg _) ((V.norm_starProjection_apply_le x).trans_eq hx) hp.le))
  rw [← heq] at hl
  exact hl.congr' (hm.mono fun n hn => by simp only [hn])

end P21481

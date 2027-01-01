import P21481.GrowthProfileOfCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem long_power_comparison (V : Submodule ℝ E)
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c) {f : E → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hl : TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x)/R^p)
      (fun x => c * ‖V.orthogonalProjectionOnto x‖^p) atTop) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ x ∈ V,
      ‖x‖^p ≤ A*(1+f x) ∧ f x ≤ B*(1+‖x‖^p) := by
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hl _ (isCompact_sphere (0:E) 1)
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.mp hu (c/2) (half_pos hc)).and (eventually_gt_atTop 0))
  have ht := (hT T le_rfl).2
  obtain ⟨M,hM,hb⟩ := ((isCompact_closedBall (0:E) T).image hf).isBounded.exists_pos_norm_le
  let A := T^p + 2/c
  let B := M + 2*c
  have ha : 0 < A := by unfold A; positivity
  have hb' : 0 < B := by unfold B; positivity
  refine ⟨A,ha,B,hb',?_⟩
  intro x hx
  have hx' := hn x
  have hpow := Real.rpow_nonneg (norm_nonneg x) p
  rcases le_total ‖x‖ T with h|h
  · have hm := hb _ (mem_image_of_mem f (mem_closedBall_zero_iff.mpr h))
    rw [Real.norm_of_nonneg hx'] at hm
    constructor
    · apply (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2/c)).trans
        (le_mul_of_one_le_right ha.le (by linarith))
    exact (hm.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2*c))).trans
      (le_mul_of_one_le_right hb'.le (by linarith))
  have hpos := ht.trans_le h
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hpos).le,inv_mul_cancel₀ hpos.ne']
  have he : ‖V.orthogonalProjectionOnto y‖ = 1 :=
    (congrArg norm (V.starProjection_eq_self_iff.mpr (V.smul_mem ‖x‖⁻¹ hx))).trans hy
  have hh := (hT _ h).1 y (mem_sphere_zero_iff_norm.mpr hy)
  have hxy : ‖x‖ • y = x := smul_inv_smul₀ hpos.ne' x
  simp only [Real.dist_eq,abs_lt,he,Real.one_rpow,mul_one,hxy] at hh
  have hr := Real.rpow_pos_of_pos hpos p
  have h1 := (le_div_iff₀ hr).mp (show c/2 ≤ f x / ‖x‖^p by linarith)
  have h2 := (div_le_iff₀ hr).mp (show f x / ‖x‖^p ≤ 2*c by linarith)
  constructor
  · have hs : ‖x‖^p ≤ 2/c*f x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      linarith
    exact hs.trans (mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ T^p))
      (by linarith) hx' ha.le)
  exact h2.trans (mul_le_mul (le_add_of_nonneg_left hM.le) (by linarith) hpow hb'.le)

end P21481

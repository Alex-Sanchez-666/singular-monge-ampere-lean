import P21481.PlaneLogDiameter
import P21481.PlaneAxialSection
import P21481.PlaneRayGrowth
open Set Metric Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_diameter_floor (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hn : ∀ x, 0 ≤ f x) {e : E} (he : ‖e‖ = 1) {w : E}
    {T : ℝ → ℝ → ℝ} {Y : ℝ × ℝ → ℝ}
    (ht : PlaneCoordinates (f ∘ planeChart e w) (planeGradient f e w e) Y T)
    (hp : PlaneRayGrowth (fun p => T p 0)) (hl : PlaneLogDiameter f) :
    ∃ B > (0:ℝ), ∀ᶠ P in atTop, P ≤ B*T P 0*Real.log P := by
  obtain ⟨C,hc',h⟩ := hl
  have hu : Tendsto (fun P => P*T P 0) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro r
    filter_upwards [hp.1.eventually (eventually_ge_atTop 1),
      eventually_ge_atTop 0,eventually_ge_atTop r] with P h1 h2 h3
    exact h3.trans (le_mul_of_one_le_right h2 h1)
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hu.eventually h,hp.1.eventually (eventually_gt_atTop 0),
    hp.2.2.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop 1] with P hP hq hlog h1
  have hpos := zero_lt_one.trans h1
  have h2 := plane_axial_section hc hd hn he ht hpos hq
  have h3 := (pow_le_pow_left₀ hpos.le h2 2).trans hP
  have h4 : Real.log (P*T P 0) ≤ 3*Real.log P := by
    rw [Real.log_mul hpos.ne' hq.ne']
    linarith only [(div_lt_iff₀ (Real.log_pos h1)).mp hlog]
  apply le_of_mul_le_mul_left _ hpos
  apply (show P*P ≤ C*(P*T P 0)*Real.log (P*T P 0) by rwa [← pow_two]).trans
  exact (mul_le_mul_of_nonneg_left h4 (mul_pos hc' (mul_pos hpos hq)).le).trans_eq (by ring)
end P21481

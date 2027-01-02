import P21481.SchauderWeights
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [MeasurableSpace E] (μ : Measure E) {H : E → F} {x : E}

theorem schauder_shrink {k : ℝ → E → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousAt H x)
    (hk : ∀ r ∈ Ioc 0 R, Integrable (k r) μ ∧ (∫ w, k r w ∂μ) = 1 ∧
      (∀ w, 0 ≤ k r w) ∧ (∀ w ∉ closedBall x r, k r w = 0) ∧
      Integrable (fun w => k r w • H w) μ) :
    Tendsto (fun r => ∫ w, k r w • H w ∂μ) (𝓝[>] 0) (𝓝 (H x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hs⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (lt_min hR hd)) |>.filter_mono nhdsWithin_le_nhds]
    with r hr hu
  have hr' : r < min R δ := hu
  obtain ⟨hi,hm,hn,hz,hj⟩ := hk r ⟨hr,(lt_min_iff.mp hr').1.le⟩
  rw [dist_eq_norm]
  have heq : (∫ w, k r w • H w ∂μ) - H x = ∫ w, k r w • (H w - H x) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub hj (hi.smul_const _),integral_smul_const,hm,one_smul]
  rw [heq]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) ?_)
  · rw [integral_mul_const,hm,one_mul]
    exact half_lt_self he
  filter_upwards with w
  by_cases hw : w ∈ closedBall x r
  · have h := hs ((mem_closedBall.mp hw).trans_lt (lt_min_iff.mp hr').2)
    rw [dist_eq_norm] at h
    rw [norm_smul,Real.norm_of_nonneg (hn w)]
    exact mul_le_mul_of_nonneg_left h.le (hn w)
  simp [hz w hw]

omit [CompleteSpace F] in
theorem schauder_scale_error {A : ℝ → F} {p : F} {r D : ℝ} (hr : 0 < r)
    (ht : Tendsto A (𝓝[>] 0) (𝓝 p))
    (hd : ∀ t ∈ Ioc 0 r, ∃ v, HasDerivAt A v t ∧ ‖v‖ ≤ D / Real.sqrt t) :
    ‖p - A r‖ ≤ 2*D * Real.sqrt r := by
  let f := fun t : ℝ => A (t^2)
  have hp := Real.sqrt_pos.mpr hr
  have he (t : ℝ) (h : t ∈ Ioc 0 (Real.sqrt r)) :
      DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ 2*D := by
    have h2 : t^2 ≤ r := (Real.le_sqrt h.1.le hr.le).mp h.2
    obtain ⟨v,hv,hb⟩ := hd _ ⟨sq_pos_of_pos h.1,h2⟩
    rw [Real.sqrt_sq h.1.le,le_div_iff₀ h.1] at hb
    have hv' : HasDerivAt f ((2*t) • v) t := by
      have hq : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by
        convert ((hasDerivAt_id' t).pow 2) using 1; norm_num
      exact hv.scomp t (h:=fun t : ℝ => t^2) hq
    refine ⟨hv'.differentiableAt,?_⟩
    rw [hv'.deriv,norm_smul,Real.norm_of_nonneg (mul_nonneg (by norm_num) h.1.le)]
    linarith
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((show Continuous (fun t : ℝ => t^2) by fun_prop).continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact sq_pos_of_pos (show (0:ℝ) < t from ht')
  have hl : Tendsto f (𝓝[>] 0) (𝓝 p) := ht.comp hs
  apply le_of_tendsto_of_tendsto ((hl.sub_const (A r)).norm)
    (show Tendsto (fun t : ℝ => 2*D * ‖t - Real.sqrt r‖) (𝓝[>] 0)
      (𝓝 (2*D * Real.sqrt r)) by
        have h : Continuous fun t : ℝ => 2*D * ‖t - Real.sqrt r‖ := by fun_prop
        simpa [Real.norm_of_nonneg hp.le] using
          (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto)
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hp |>.filter_mono nhdsWithin_le_nhds]
    with t ht' hle
  have h := (convex_Ioc (0:ℝ) (Real.sqrt r)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (he w hw).1) (fun w hw => (he w hw).2) (right_mem_Ioc.mpr hp)
    (show t ∈ Ioc 0 (Real.sqrt r) from ⟨ht',hle.le⟩)
  simpa only [f,Real.sq_sqrt hr.le] using h
end P21481

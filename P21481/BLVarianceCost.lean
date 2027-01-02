import P21481.BLTiltCompare
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} {F g A : E → ℝ}

/-- Local variance from a bounded midpoint cost, with the sharp coefficient.
Only almost-everywhere convergence of the cost is needed. -/
theorem bl_variance_of_cost (hF : Continuous F) (hg : Continuous g)
    (hz : (∫ x in ball (0:E) R, Real.exp (-F x) * g x ∂μ) = 0)
    (hR : 0 < R) (C : ℝ → E → ℝ) {M : ℝ}
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (C t) ∧
      (∀ x ∈ ball (0:E) R, 0 ≤ C t x ∧ C t x ≤ M) ∧
      ∀ x ∈ ball (0:E) R, ∀ y ∈ ball (0:E) R,
        let z := (1/2:ℝ) • x + (1/2:ℝ) • y
        t*(g x - g y) - (F x + F y - 2*F z) ≤ t^2*C t z)
    (ht : ∀ᵐ x ∂μ.restrict (ball (0:E) R), Tendsto (fun t => C t x) (𝓝[>] 0) (𝓝 (A x))) :
    (∫ x in ball (0:E) R, Real.exp (-F x) * (g x)^2 ∂μ) ≤
      ∫ x in ball (0:E) R, Real.exp (-F x) * A x ∂μ := by
  obtain ⟨z,_,hmax⟩ := (isCompact_closedBall (0:E) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hR.le⟩ hg.abs.continuousOn
  have hb (x : E) (hx : x ∈ ball (0:E) R) : |g x| ≤ |g z| := hmax (ball_subset_closedBall hx)
  have hi : Tendsto (fun t => ∫ x in ball (0:E) R, Real.exp (-F x) * C t x ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x in ball (0:E) R, Real.exp (-F x) * A x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp (-F x) * M)
    · exact hc.mono fun _ h => ((show Continuous (fun x => Real.exp (-F x)) by fun_prop).mul h.1).aestronglyMeasurable
    · filter_upwards [hc] with t h
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (h.2.1 x hx).1)]
      exact mul_le_mul_of_nonneg_left (h.2.1 x hx).2 (Real.exp_pos _).le
    · exact bl_ball_integrable μ R ((show Continuous (fun x => Real.exp (-F x)) by fun_prop).mul continuous_const)
    exact ht.mono fun x h => h.const_mul _
  have he : Tendsto (fun t : ℝ => Real.exp (t^2/2*M)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => Real.exp (t^2/2*M)) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
  let V := ∫ x in ball (0:E) R, Real.exp (-F x) * (g x)^2 ∂μ
  have hv : Tendsto (fun a : ℝ => 2*a*V) (𝓝[<] (1/2)) (𝓝 V) := by
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using (show Continuous (fun a : ℝ => 2*a*V) by fun_prop).continuousWithinAt
      (x := (1/2:ℝ)) (s := Iio (1/2)) |>.tendsto
  apply le_of_tendsto hv
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hh := he.mul hi
  rw [one_mul] at hh
  apply ge_of_tendsto hh
  filter_upwards [hc,bl_tilt_compare μ hF hg hz (a:=a) ha hb] with t h h'
  exact h' _ _ h.1 h.2.1 h.2.2
end P21481

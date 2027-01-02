import P21481.DirIntegralVariation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem dir_ray_small (hi : Integrable h μ) (hc : UniformContinuous h)
    {w : E} (hw : w ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, h ((n:ℝ) • w) < ε := by
  by_contra! hh
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp hc (ε/2) (half_pos he)
  let B := fun n : ℕ => ball ((n:ℝ) • w) r
  have ht : Tendsto (fun n => ∫ x in B n, h x ∂μ) atTop (𝓝 0) := by
    have hm (n : ℕ) : MeasurableSet (B n) := measurableSet_ball
    simp_rw [← integral_indicator (hm _)]
    rw [← integral_zero E ℝ (μ:=μ)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
    · exact fun n => (hi.indicator (hm n)).aestronglyMeasurable
    · exact hi.norm
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ B n <;> simp [hx]
    filter_upwards with x
    obtain ⟨N,hN⟩ := exists_nat_gt ((‖x‖+r)/‖w‖)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnx : x ∉ B n := by
      intro hx
      have a := dist_triangle ((n:ℝ) • w) x 0
      rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),dist_comm _ x] at a
      have b := (div_lt_iff₀ (norm_pos_iff.mpr hw)).mp
        (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
      linarith [mem_ball.mp hx]
    exact (indicator_of_notMem hnx h).symm
  have hpos : 0 < μ.real (ball (0:E) r) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_ne_top
  apply (not_le_of_gt (mul_pos hpos (half_pos he)))
  apply ge_of_tendsto ht
  filter_upwards with n
  have a := setIntegral_mono_on (μ:=μ) (s:=B n)
    (integrableOn_const (C:=ε/2) measure_ball_ne_top) hi.integrableOn
    measurableSet_ball (fun x hx => by
      have b := hu (mem_ball.mp hx)
      rw [Real.dist_eq,abs_lt] at b
      linarith [hh n])
  unfold B at a
  rw [setIntegral_const,smul_eq_mul,measureReal_def,μ.addHaar_ball_center] at a
  exact a
end P21481

import P21481.DirCost
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)

variable [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]

theorem dir_large_ball [Nontrivial E] {b : ℝ} (hb : 0 ≤ b) :
    ∃ R : ℝ, 0 < R ∧ b+1 ≤ μ.real (ball (0:E) R) := by
  let V := μ.real (ball (0:E) 1)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  let r := (b+1)/V+1
  have hr : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  have hp := lt_of_lt_of_le zero_lt_one hr
  refine ⟨r,hp,?_⟩
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have he : r ≤ r ^ Module.finrank ℝ E := by
    simpa using (pow_le_pow_right₀ hr hd)
  have hm : b+1 ≤ r * V := (div_le_iff₀ hv).mp (le_add_of_nonneg_right zero_le_one)
  rw [measureReal_def,μ.addHaar_ball_of_pos _ hp,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by positivity)]
  exact hm.trans (mul_le_mul_of_nonneg_right he hv.le)

theorem dir_anchor_bound {R : ℝ} (hh : DirAdmissible μ L h) :
    μ.real (ball (0:E) R) * (h 0 - L * R) ≤ ∫ y, h y ∂μ := by
  apply le_trans _ (setIntegral_le_integral (s:=ball (0:E) R) hh.2.2
    (Eventually.of_forall hh.1))
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrableOn_const measure_ball_ne_top)
    hh.2.2.integrableOn measurableSet_ball
  intro y hy
  have he := hh.2.1.dist_le_mul 0 y
  rw [Real.dist_eq,dist_zero_left,abs_le] at he
  linarith [mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le L.coe_nonneg]

omit [μ.IsAddHaarMeasure] in
theorem dir_cost_bound (hk : IsCompact K) (hh : DirAdmissible μ L h)
    (hu : ContinuousOn (dirPrimal K h) K) :
    (∫ y, h y ∂μ) - ν.real K * h 0 ≤ dirCost μ ν K h := by
  have he := setIntegral_mono_on (μ:=ν) (s:=K)
    (integrableOn_const (C:= -h 0) (measure_ne_top ν K)) (hu.integrableOn_compact hk)
    hk.measurableSet (fun _ hx => (dir_primal_bounds hk hh.1 hx).1)
  rw [setIntegral_const,smul_eq_mul] at he
  unfold dirCost
  linarith
end P21481

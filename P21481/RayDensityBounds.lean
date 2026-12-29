import P21481.RayDensity
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
theorem ray_density_bounds {a : ℕ} (ha : 0 < a) (hd : Module.finrank ℝ E = a+3)
    (he : ‖e‖ = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ y : E, 0 < ⟪e,y⟫ →
      c ≤ inverseDensity μ (rayF e a) (rayJ e a) y ∧
      inverseDensity μ (rayF e a) (rayJ e a) y ≤ C := by
  let K := (2*((a:ℝ)+2))^(a+2)/μ.real (ball (0:E) 1)
  have hv : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0:E) one_pos).ne' measure_ball_ne_top
  have hk : 0 < K := by unfold K; positivity
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  refine ⟨K*a/((a:ℝ)+4)^(a+2),K*((a:ℝ)+4)/(a:ℝ)^(a+2),by positivity,?_,?_⟩
  · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hk.le)
      (by positivity) (pow_le_pow_left₀ hp.le (by linarith) _)
  intro y hb
  rw [ray_density_formula μ hd he hb]
  obtain ⟨hu,hu'⟩ := rayU_bounds he hb
  obtain ⟨hr,hr'⟩ := rayF_ratio_bounds a he hb
  have hs := hp.trans_le hr
  constructor
  · exact div_le_div₀ (mul_nonneg hk.le (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith) hk.le) (by positivity)
      (pow_le_pow_left₀ hs.le hr' _)
  exact div_le_div₀ (mul_nonneg hk.le (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith) hk.le) (by positivity)
    (pow_le_pow_left₀ hp.le hr _)
end P21481

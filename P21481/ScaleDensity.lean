import P21481.RadialImageChange
open MeasureTheory Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem inverseDensity_of_scale {n : ℕ} (hd : Module.finrank ℝ E = n+1)
    {X : Set E} {F : E → E} {J : E → E →L[ℝ] E} {S : E → ℝ}
    {b B c C : ℝ} (hb : 0 < b) (hB : 0 < B) (hc : 0 < c) (hC : 0 < C)
    (hf : ∀ y ∈ X, 0 < S y ∧ b*S y ≤ ‖F y‖ ∧ ‖F y‖ ≤ B*S y)
    (hj : ∀ y ∈ X, c*S y^n ≤ |(J y).det| ∧ |(J y).det| ≤ C*S y^n) :
    ∃ p P : ℝ, 0 < p ∧ p ≤ P ∧ ∀ y ∈ X,
      p ≤ inverseDensity μ F J y ∧ inverseDensity μ F J y ≤ P := by
  let K := ((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹
  have hv : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0:E) one_pos).ne' measure_ball_ne_top
  have hk : 0 < K := by unfold K; rw [hd]; positivity
  refine ⟨c*K/B^n,max (c*K/B^n) (C*K/b^n),by positivity,le_max_left _ _,?_⟩
  intro y hy
  obtain ⟨hs,h1,h2⟩ := hf y hy
  have hn := (mul_pos hb hs).trans_le h1
  have he : 1 - (Module.finrank ℝ E : ℝ) = -(n:ℝ) := by rw [hd]; push_cast; ring
  rw [inverseDensity,he,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,← mul_assoc,← div_eq_mul_inv]
  change c*K/B^n ≤ |(J y).det| * K/‖F y‖^n ∧ |(J y).det| * K/‖F y‖^n ≤ _
  constructor
  · calc
      _ = (c*S y^n)*K/(B*S y)^n := by rw [mul_pow]; field_simp
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hj y hy).1 hk.le)
        (by positivity) (pow_le_pow_left₀ hn.le h2 _)
  apply le_trans _ (le_max_right _ _)
  calc
    _ ≤ (C*S y^n)*K/(b*S y)^n :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hj y hy).2 hk.le)
        (by positivity) (pow_le_pow_left₀ (by positivity) h1 _)
    _ = _ := by rw [mul_pow]; field_simp
end P21481

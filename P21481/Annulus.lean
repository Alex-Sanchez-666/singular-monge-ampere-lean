import P21481.Radial

/-! Density comparison on a dyadic annulus, for the slab estimate in Lemma regions. -/
namespace P21481
open MeasureTheory Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem annulus_power_cancel {r : ℝ} (hr : 0 < r) :
    r ^ (Module.finrank ℝ E - 1) *
      r ^ (1 - (Module.finrank ℝ E : ℝ)) = 1 := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rw [← Real.rpow_natCast, ← Real.rpow_add hr]
  have he : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) +
      (1 - (Module.finrank ℝ E : ℝ)) = 0 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  rw [he, Real.rpow_zero]

omit [BorelSpace E] in
/-- On an annulus of radii r and 2r, a Euclidean volume bound of order
t r^(d-1) gives a singular radial mass bound of order t. -/
theorem annulus_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Set E} {r t K : ℝ} (hr : 0 < r) (_ht : 0 < t) (_hK : 0 ≤ K)
    (hS : MeasurableSet S)
    (hsub : S ⊆ {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r})
    (hvol : μ.real S ≤ K * t * r ^ (Module.finrank ℝ E - 1)) :
    (singularRadialMeasure μ).real S ≤
      ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * K * t := by
  let C : ℝ := ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hexp : 1 - (Module.finrank ℝ E : ℝ) ≤ 0 := by linarith
  have hrpow : 0 ≤ r ^ (1 - (Module.finrank ℝ E : ℝ)) :=
    Real.rpow_nonneg hr.le _
  have hball : S ⊆ closedBall (0 : E) (2 * r) := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using (hsub hx).2
  have hfinite : μ S ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hball) measure_closedBall_lt_top)
  have hmass : singularRadialMeasure μ S ≤
      ENNReal.ofReal (C * r ^ (1 - (Module.finrank ℝ E : ℝ))) * μ S := by
    rw [singularRadialMeasure, withDensity_apply _ hS]
    calc
      _ ≤ ∫⁻ _x in S, ENNReal.ofReal
          (C * r ^ (1 - (Module.finrank ℝ E : ℝ))) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with x hx
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr (hsub hx).1 hexp) hC
      _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC hrpow)] at hreal
  change (singularRadialMeasure μ).real S ≤
    (C * r ^ (1 - (Module.finrank ℝ E : ℝ))) * μ.real S at hreal
  calc
    (singularRadialMeasure μ).real S ≤
        (C * r ^ (1 - (Module.finrank ℝ E : ℝ))) * μ.real S := hreal
    _ ≤ (C * r ^ (1 - (Module.finrank ℝ E : ℝ))) *
        (K * t * r ^ (Module.finrank ℝ E - 1)) :=
      mul_le_mul_of_nonneg_left hvol (mul_nonneg hC hrpow)
    _ = C * K * t *
        (r ^ (Module.finrank ℝ E - 1) * r ^ (1 - (Module.finrank ℝ E : ℝ))) := by ring
    _ = C * K * t := by rw [annulus_power_cancel (E := E) hr, mul_one]

end P21481

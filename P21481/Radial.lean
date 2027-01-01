import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The normalized singular radial reference measure

The density is exactly equation (source) of arXiv:2612.45031, with Haar measure
as the underlying volume. Its value at the origin does not affect the
measure in positive dimension.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace P21481

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The singular radial measure with radial interval density one. -/
noncomputable def singularRadialMeasure (μ : Measure E) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal
    (((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
      ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ))))

variable [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Polar integration restricted to a ball, in a form tailored to a
radial real-valued density. -/
theorem integral_ball_radial (f : ℝ → ℝ) (r : ℝ) :
    ∫ x in ball (0 : E) r, f ‖x‖ ∂μ =
      (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) *
      ∫ t in Ioo 0 r, t ^ (Module.finrank ℝ E - 1) * f t := by
  calc
    _ = ∫ x, (Iio r).indicator f ‖x‖ ∂μ := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with x
      simp [indicator]
    _ = (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) *
        ∫ t in Ioi 0, t ^ (Module.finrank ℝ E - 1) * (Iio r).indicator f t := by
      simpa [smul_eq_mul, mul_assoc] using
        integral_fun_norm_addHaar μ ((Iio r).indicator f)
    _ = _ := by
      congr 1
      have heq : (fun t : ℝ => t ^ (Module.finrank ℝ E - 1) *
          (Iio r).indicator f t) =
          (Iio r).indicator (fun t => t ^ (Module.finrank ℝ E - 1) * f t) := by
        funext t
        by_cases ht : t ∈ Iio r <;> simp [indicator, ht]
      rw [heq, setIntegral_indicator measurableSet_Iio]
      rfl

private theorem radial_power_cancel {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    t ^ (d - 1) * t ^ (1 - (d : ℝ)) = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]
  have hsum : ((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ)) = 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hsum, Real.rpow_zero]

omit [BorelSpace E] in
private theorem radial_normalization_pos :
    0 < (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) := by
  apply mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
  exact ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 zero_lt_one))
    measure_ball_ne_top

/-- The singular real-valued density is integrable on each ball. -/
theorem singularRadialDensity_integrableOn (r : ℝ) :
    IntegrableOn (fun x : E =>
      (((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
      ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)))) (ball 0 r) μ := by
  rw [integrableOn_fun_norm_addHaar μ (f := fun t : ℝ =>
    ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
      t ^ (1 - (Module.finrank ℝ E : ℝ)))]
  apply (integrableOn_congr_fun (g := fun _ =>
    ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹) ?_
    measurableSet_Ioo).mpr
  · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · intro t ht
    simp only [smul_eq_mul]
    rw [mul_left_comm, radial_power_cancel Module.finrank_pos ht.1, mul_one]

/-- The density integrates to the radius, exactly matching the source
normalization in the manuscript. -/
theorem singularRadialDensity_integral_ball {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : E) r,
      (((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
      ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ))) ∂μ = r := by
  rw [integral_ball_radial μ (fun t : ℝ =>
    ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
      t ^ (1 - (Module.finrank ℝ E : ℝ))) r]
  have heq : ∫ t in Ioo 0 r,
      t ^ (Module.finrank ℝ E - 1) *
      (((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
      t ^ (1 - (Module.finrank ℝ E : ℝ))) =
      r * ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ := by
    calc
      _ = ∫ _t in Ioo 0 r,
          ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp only
        rw [mul_left_comm, radial_power_cancel Module.finrank_pos ht.1, mul_one]
      _ = _ := by simp [Real.volume_real_Ioo, hr.le, smul_eq_mul]
  rw [heq]
  have hne := ne_of_gt (radial_normalization_pos μ)
  rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]

/-- An open ball of positive radius has exactly that radial mass. -/
theorem singularRadialMeasure_ball {r : ℝ} (hr : 0 < r) :
    singularRadialMeasure μ (ball (0 : E) r) = ENNReal.ofReal r := by
  rw [singularRadialMeasure, withDensity_apply _ measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal (singularRadialDensity_integrableOn μ r)]
  · rw [singularRadialDensity_integral_ball μ hr]
  · filter_upwards with x
    exact mul_nonneg (inv_nonneg.mpr (radial_normalization_pos μ).le)
      (Real.rpow_nonneg (norm_nonneg x) _)

/-- Spheres remain null after weighting Haar measure by the singular
density, including the sphere of radius zero. -/
theorem singularRadialMeasure_sphere (x : E) (r : ℝ) :
    singularRadialMeasure μ (sphere x r) = 0 := by
  exact (withDensity_absolutelyContinuous μ _) (μ.addHaar_sphere x r)

/-- A closed ball has the same mass as its radius. -/
theorem singularRadialMeasure_closedBall {r : ℝ} (hr : 0 < r) :
    singularRadialMeasure μ (closedBall (0 : E) r) = ENNReal.ofReal r := by
  rw [← sphere_union_ball, measure_union sphere_disjoint_ball measurableSet_ball,
    singularRadialMeasure_sphere μ, zero_add, singularRadialMeasure_ball μ hr]

end P21481

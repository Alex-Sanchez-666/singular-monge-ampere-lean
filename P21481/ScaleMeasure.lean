import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import P21481.Radial

/-! Exact linear scaling of the singular radial reference measure. -/
namespace P21481
open MeasureTheory Metric Set
open scoped Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dilation by R multiplies the radial reference mass by R, including infinite
masses. No integrability or finiteness assumption is needed. -/
theorem radial_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : ℝ} (hR : 0 < R) {s : Set E} (hs : MeasurableSet s) :
    singularRadialMeasure μ (R • s) =
      ENNReal.ofReal R * singularRadialMeasure μ s := by
  let d := Module.finrank ℝ E
  let C : ℝ := ((d : ℝ) * μ.real (ball (0 : E) 1))⁻¹
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (C * ‖x‖ ^ (1 - (d : ℝ)))
  have hf : Measurable f :=
    (measurable_const.mul (measurable_norm.pow_const (1 - (d : ℝ)))).ennreal_ofReal
  have hRs : MeasurableSet (R • s) :=
    (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding.measurableSet_image.mpr hs
  have hpre : (fun x : E => R⁻¹ • x) ⁻¹' s = R • s := by
    ext x
    constructor
    · intro hx
      exact mem_smul_set.mpr ⟨R⁻¹ • x, hx, smul_inv_smul₀ hR.ne' x⟩
    · intro hx
      rcases mem_smul_set.mp hx with ⟨y, hy, rfl⟩
      simpa only [mem_preimage, inv_smul_smul₀ hR.ne'] using hy
  have hchange := setLIntegral_map (μ := μ) hs
    (hf.comp (measurable_const_smul R)) (measurable_const_smul R⁻¹)
  rw [μ.map_addHaar_smul (inv_ne_zero hR.ne'), hpre,
    Measure.restrict_smul, lintegral_smul_measure] at hchange
  simp only [Function.comp_apply, smul_inv_smul₀ hR.ne', smul_eq_mul, inv_pow, inv_inv,
    abs_of_pos (pow_pos hR _)] at hchange
  have hhom (x : E) : f (R • x) = ENNReal.ofReal (R ^ (1 - (d : ℝ))) * f x := by
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le (norm_nonneg x)]
    rw [show C * (R ^ (1 - (d : ℝ)) * ‖x‖ ^ (1 - (d : ℝ))) =
      R ^ (1 - (d : ℝ)) * (C * ‖x‖ ^ (1 - (d : ℝ))) by ring]
    exact ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)
  have hpow : ENNReal.ofReal (R ^ d) * ENNReal.ofReal (R ^ (1 - (d : ℝ))) =
      ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hR.le d), ← Real.rpow_natCast,
      ← Real.rpow_add hR]
    congr 1
    rw [show (d : ℝ) + (1 - (d : ℝ)) = 1 by ring, Real.rpow_one]
  have hint : ∫⁻ x in s, f (R • x) ∂μ =
      ENNReal.ofReal (R ^ (1 - (d : ℝ))) * ∫⁻ x in s, f x ∂μ := by
    simp_rw [hhom]
    exact lintegral_const_mul _ hf
  change (μ.withDensity f) (R • s) = ENNReal.ofReal R * (μ.withDensity f) s
  rw [withDensity_apply f hRs, withDensity_apply f hs, ← hchange, hint]
  change ENNReal.ofReal (R ^ d) *
      (ENNReal.ofReal (R ^ (1 - (d : ℝ))) * ∫⁻ x in s, f x ∂μ) = _
  rw [← mul_assoc, hpow]

end P21481

import P21481.EllipsoidComparison
import P21481.CartesianDensity
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open scoped Pointwise

theorem cartesian_comparison (T L : E ≃ₗ[ℝ] E) {t : ℝ}
    (ht : 0 < t) (hT : ∀ x : E, T x = t • L.symm x)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    {D A : Set E} {u : E → ℝ} {c C : ℝ} (hA : MeasurableSet A)
    (hb : ENNReal.ofReal c * singularRadialMeasure μ (T '' A) ≤ μ (slopeImage D u (T '' A)) ∧
      μ (slopeImage D u (T '' A)) ≤ ENNReal.ofReal C * singularRadialMeasure μ (T '' A)) :
    let J := ENNReal.ofReal (t / volumeFactor L ^ 2) * cartesianIntegral μ L A
    let V := μ (slopeImage (T ⁻¹' D) (fun x => u (T x)/t) A)
    ENNReal.ofReal c * J ≤ V ∧ V ≤ ENNReal.ofReal C * J := by
  have he : T '' A = t • (L ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mem_smul_set.mpr ⟨L.symm y,by simpa using hy,(hT y).symm⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
    exact ⟨L y,hy,by rw [hT,L.symm_apply_apply]⟩
  have hv := volumeFactor_pos L
  have hcancel : ENNReal.ofReal (volumeFactor L)⁻¹ * ENNReal.ofReal (volumeFactor L) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hv).le,inv_mul_cancel₀ hv.ne',ENNReal.ofReal_one]
  rw [slope_volume_transform μ T L ht hpair,he,radial_cartesian μ L ht hA] at hb
  have ha := mul_le_mul_of_nonneg_left hb.1
    (show 0 ≤ ENNReal.ofReal (volumeFactor L)⁻¹ from bot_le)
  have hz := mul_le_mul_of_nonneg_left hb.2
    (show 0 ≤ ENNReal.ofReal (volumeFactor L)⁻¹ from bot_le)
  rw [← mul_assoc _ (ENNReal.ofReal (volumeFactor L)),hcancel,one_mul] at ha hz
  dsimp
  rw [div_eq_mul_inv,← inv_pow,ENNReal.ofReal_mul ht.le,ENNReal.ofReal_pow (inv_pos.mpr hv).le,
    pow_two]
  constructor
  · exact le_trans (le_of_eq (by ac_rfl)) ha
  · exact le_trans hz (le_of_eq (by ac_rfl))
end P21481

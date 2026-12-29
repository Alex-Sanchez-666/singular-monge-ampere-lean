import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import P21481.Radial
open MeasureTheory Metric Set
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_dilate (μ : Measure E) [μ.IsAddHaarMeasure] (u : E → ℝ) (r : ℝ) :
    (∫ x in closedBall (0:E) r, u ((2:ℝ) • x) ∂singularRadialMeasure μ) =
    (1/2:ℝ) * ∫ x in closedBall (0:E) (2*r), u x ∂singularRadialMeasure μ := by
  let d := Module.finrank ℝ E
  let c := ((d:ℝ) * μ.real (ball (0:E) 1))⁻¹
  let w (x : E) : ℝ := c * ‖x‖ ^ (1-(d:ℝ))
  have hm : Measurable (fun x => ENNReal.ofReal (w x)) := by
    unfold w
    fun_prop
  have hi (f : E → ℝ) (s : ℝ) :
      (∫ x in closedBall (0:E) s, f x ∂singularRadialMeasure μ) =
      ∫ x in closedBall (0:E) s, w x * f x ∂μ := by
    unfold singularRadialMeasure
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm _ f measurableSet_closedBall]
    · apply setIntegral_congr_fun measurableSet_closedBall
      intro x _
      dsimp only
      rw [ENNReal.toReal_ofReal (show 0 ≤ w x by unfold w c; positivity), smul_eq_mul]
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hw (x : E) : w ((2:ℝ) • x) = (2 / 2^d) * w x := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.mul_rpow (by norm_num) (norm_nonneg _),Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_one, Real.rpow_natCast]
    ring
  rw [hi,hi]
  have hs : (2:ℝ) • closedBall (0:E) r = closedBall (0:E) (2*r) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (by norm_num : (0:ℝ) ≤ 2)] at *
      linarith
    · intro h
      refine ⟨(2:ℝ)⁻¹ • x, ?_, smul_inv_smul₀ (by norm_num) x⟩
      simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (by norm_num : (0:ℝ) ≤ 2⁻¹)] at *
      linarith
  have he := μ.setIntegral_comp_smul (fun x => w x * u x) (closedBall 0 r)
    (by norm_num : (2:ℝ) ≠ 0)
  rw [hs, abs_of_pos (by positivity), smul_eq_mul] at he
  simp_rw [hw, mul_assoc] at he
  rw [integral_const_mul] at he
  change (2 / 2^d) * _ = ((2:ℝ)^d)⁻¹ * _ at he
  field_simp at he
  linarith
end P21481

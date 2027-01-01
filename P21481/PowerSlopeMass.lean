import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem power_slope_mass (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ}
    (hk : 0 < k) (hd : Module.finrank ℝ E = k) {c : ℝ} (hc : 0 < c) :
    let G := fun x : E => c * ‖x‖ ^ (1+1/(k:ℝ))
    μ (slopeImage univ G (ball 0 1 \ {0})) =
      ENNReal.ofReal ((c*(1+1/(k:ℝ)))^k * μ.real (ball (0:E) 1)) := by
  intro G
  let ω := μ.real (ball (0:E) 1)
  have hw : 0 < ω := inv_pos.mp (ball_density_pos μ)
  let a := c*(1+1/(k:ℝ))
  have ha : 0 < a := by unfold a; positivity
  let b := a * ω^((k:ℝ)⁻¹)
  have hb : 0 < b := by unfold b; positivity
  have he : G = b • modelRadial k ω := by
    funext x
    simp only [G,Pi.smul_apply,smul_eq_mul,b,a,modelRadial,one_div,Real.inv_rpow hw.le]
    field_simp
  have hm := model_radial_mass μ hk hd isOpen_univ
    (subset_univ (ball (0:E) 1 \ {0})) (measurableSet_ball.diff (measurableSet_singleton _))
    (by simp)
  have hz : singularRadialMeasure μ {0} = 0 :=
    (show singularRadialMeasure μ ≪ μ from withDensity_absolutelyContinuous _ _) (measure_singleton _)
  rw [he,scaled_support_image hb,μ.addHaar_smul_of_nonneg hb.le,hd,hm,
    measure_sdiff_null hz,singularRadialMeasure_ball μ one_pos,ENNReal.ofReal_one,mul_one]
  have hx : b^k = a^k * ω := by
    rw [show b = a * ω^((k:ℝ)⁻¹) by rfl,mul_pow,Real.rpow_inv_natCast_pow hw.le hk.ne']
  rw [hx]

end P21481

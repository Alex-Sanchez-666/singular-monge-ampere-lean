import P21481.RadialDensityIntegral
import P21481.OrthogonalDensityIntegral
import P21481.OrthogonalCylinderMass
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem orthogonal_radial_map (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) (ν : Measure V) [ν.IsAddHaarMeasure]
    (hk : 2 ≤ Module.finrank ℝ V) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      (singularRadialMeasure μ).map V.orthogonalProjectionOnto = c • singularRadialMeasure ν := by
  have : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨C,hC⟩ := orthogonal_density_integral μ V ν
  let a := ENNReal.ofReal (((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹)
  let b := ENNReal.ofReal (((Module.finrank ℝ V : ℝ) * ν.real (ball (0:V) 1))⁻¹)
  have hb : 0 < b := ENNReal.ofReal_pos.mpr (density_constant_pos ν)
  let c := a * C * b⁻¹
  have he : (singularRadialMeasure μ).map V.orthogonalProjectionOnto =
      c • singularRadialMeasure ν := by
    ext A hA
    let g := A.indicator (1 : V → ℝ≥0∞)
    have hg : Measurable g := measurable_one.indicator hA
    have hP := V.orthogonalProjectionOnto.continuous.measurable
    have hi (ξ : Measure V) : ξ A = ∫⁻ x, g x ∂ξ := (lintegral_indicator_one hA).symm
    rw [Measure.smul_apply,smul_eq_mul,hi,hi (singularRadialMeasure ν),
      lintegral_map hg hP,radial_density_integral μ _ (show Measurable
        (fun x => g (V.orthogonalProjectionOnto x)) from hg.comp hP),
      radial_density_integral ν g hg,hC g hg]
    change a * (C * _) = (a * C * b⁻¹) * (b * _)
    rw [mul_assoc (a*C),← mul_assoc b⁻¹,ENNReal.inv_mul_cancel hb.ne' ENNReal.ofReal_ne_top,
      one_mul,mul_assoc]
  have h := orthogonal_cylinder_mass μ V hk
  dsimp only at h
  rw [he,Measure.smul_apply,smul_eq_mul,singularRadialMeasure_ball ν one_pos,
    ENNReal.ofReal_one,mul_one] at h
  exact ⟨c,h.1,h.2,he⟩
end P21481

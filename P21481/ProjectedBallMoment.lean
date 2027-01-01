import P21481.AERayWitness
import P21481.EllipsoidMass
import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem projected_ball_moment (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) [Nontrivial V] :
    (singularRadialMeasure μ).map V.starProjection (ball 0 1) =
      angularMoment μ V.starProjection.toLinearMap := by
  let Q := V.starProjection
  let K := LinearMap.ker Q.toLinearMap
  have hk : K ≠ ⊤ := by
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    intro h
    have h0 : (v:E) ∈ K := by rw [h]; trivial
    change V.starProjection v = 0 at h0
    rw [V.starProjection_eq_self_iff.mpr v.property] at h0
    exact hv (Subtype.ext h0)
  have hn : ∀ᵐ x ∂μ, x ∉ K := by
    rw [ae_iff,show {x : E | ¬ x ∉ K} = (K : Set E) by ext; simp]
    exact Measure.addHaar_submodule μ K hk
  let A := Q ⁻¹' ball (0:E) 1
  have hm : MeasurableSet A := Q.continuous.measurable measurableSet_ball
  rw [Measure.map_apply V.starProjection.continuous.measurable measurableSet_ball,
    ← lintegral_indicator_one hm,singular_polar_integral μ _ (measurable_one.indicator hm)]
  unfold angularMoment
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_ray_witness μ hn] with θ hθ
  obtain ⟨r,_,hr⟩ := hθ
  have hq : 0 < ‖Q (θ:E)‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hr
    change Q (r • (θ:E)) = 0
    rw [map_smul,h,smul_zero]
  have he : EqOn (fun s : ℝ => A.indicator (1 : E → ℝ≥0∞) (s • (θ:E)))
      ((Iio (1 / ‖Q (θ:E)‖)).indicator 1) (Ioi (0:ℝ)) := by
    intro s hs
    have hs' : 0 < s := hs
    simp only [A,indicator,mem_preimage,mem_ball_zero_iff,map_smul,norm_smul,
      Real.norm_of_nonneg hs'.le,mem_Iio,lt_div_iff₀ hq,Pi.one_apply]
  rw [setLIntegral_congr_fun measurableSet_Ioi he,lintegral_indicator_one measurableSet_Iio,
    Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,
    sub_zero,one_div]
  rfl

end P21481

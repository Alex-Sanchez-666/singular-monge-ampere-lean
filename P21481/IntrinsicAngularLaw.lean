import P21481.IntrinsicDirections
import P21481.IntrinsicPolarIntegral
import P21481.WeightedDirectionOpen
import P21481.AngularRepresentation
import P21481.AngularNormalizer
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem intrinsic_angular_law (W : Submodule ℝ E) [Nontrivial W]
    (ν : Measure W) [ν.IsAddHaarMeasure] (T : W ≃ₗ[ℝ] W)
    {c : ℝ≥0∞} (hc : 0 < c) (ht : c ≠ ∞) :
    ∃ α : Measure E, AngularRepresentation W
      (c • (singularRadialMeasure ν).map (fun w : W => (T w : E))) α := by
  let Y := fun θ : sphere (0:W) 1 => (T θ.val : E)
  let G := fun θ => ‖Y θ‖⁻¹ • Y θ
  let w := fun θ => ENNReal.ofReal (‖Y θ‖⁻¹)
  let a := c * sphereFactor ν
  let α := a • (ν.toSphere.withDensity w).map G
  obtain ⟨hy,hp,hg,hr⟩ := intrinsic_directions W T
  have hw : Measurable w := hy.norm.measurable.inv.ennreal_ofReal
  have hw' (θ) : 0 < w θ := ENNReal.ofReal_pos.mpr (inv_pos.mpr (hp θ))
  obtain ⟨ha,hfin⟩ := angular_normalizer ν T hc ht
  have hopen (U : Set E) (ho : IsOpen U) :
      0 < α U ↔ (U ∩ {x : E | x ∈ W ∧ ‖x‖ = 1}).Nonempty := by
    rw [← hr]
    exact weighted_direction_open ν.toSphere hw hw' hg ha ho
  refine ⟨α,?_,?_,hopen,?_⟩
  · obtain ⟨v,hv⟩ : ∃ v : W, ‖v‖ = 1 := exists_norm_eq W zero_le_one
    exact (hopen univ isOpen_univ).mpr ⟨v,mem_univ _,v.property,hv⟩
  · unfold α
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hg.measurable MeasurableSet.univ,
      preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hfin
  intro f hf
  let I := fun y : E => ∫⁻ r in Ioi (0:ℝ), f (r • y) ∂volume
  have hi : Measurable I := ray_integral_measurable hf
  rw [intrinsic_polar_integral W ν T c hf]
  change a * (∫⁻ θ, I (Y θ) ∂ν.toSphere) = ∫⁻ y, I y ∂α
  unfold α
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hi hg.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun θ => I (G θ)) from
      hi.comp hg.measurable)]
  exact congrArg (a * ·) (lintegral_congr fun θ => normalize_ray_integral hf (hp θ))
end P21481

import P21481.ProjectedUnitMass
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem intrinsic_directions (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) :
    let Y := fun θ : sphere (0:W) 1 => (T θ.val : E)
    let G := fun θ => ‖Y θ‖⁻¹ • Y θ
    Continuous Y ∧ (∀ θ, 0 < ‖Y θ‖) ∧ Continuous G ∧
      Set.range G = {x : E | x ∈ W ∧ ‖x‖ = 1} := by
  intro Y G
  have hc : Continuous Y := continuous_subtype_val.comp
    ((show Continuous T from T.toContinuousLinearEquiv.continuous).comp continuous_subtype_val)
  have hp (θ : sphere (0:W) 1) : 0 < ‖Y θ‖ := by
    change 0 < ‖T θ.val‖
    apply norm_pos_iff.mpr
    intro hz
    have hh := T.injective (hz.trans (map_zero T).symm)
    have hn : ‖θ.val‖ = 1 := by simp
    simp [hh] at hn
  refine ⟨hc,hp,(hc.norm.inv₀ (fun θ => (hp θ).ne')).smul hc,?_⟩
  ext x
  constructor
  · rintro ⟨θ,rfl⟩
    refine ⟨W.smul_mem _ (T θ.val).property,?_⟩
    unfold G
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp θ)).le,inv_mul_cancel₀ (hp θ).ne']
  rintro ⟨hx,hn⟩
  let w : W := ⟨x,hx⟩
  let v := T.symm w
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h : w = 0 := by rw [← T.apply_symm_apply w,show T.symm w = 0 from hz,map_zero]
    have hw : ‖w‖ = 1 := hn
    simp [h] at hw
  let θ : sphere (0:W) 1 := ⟨‖v‖⁻¹ • v,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hv).le,
      inv_mul_cancel₀ hv.ne']⟩
  have hy : Y θ = ‖v‖⁻¹ • x := by
    change (T (‖v‖⁻¹ • T.symm w) : E) = _
    rw [map_smul,T.apply_symm_apply]
    rfl
  refine ⟨θ,?_⟩
  unfold G
  rw [hy,norm_smul,hn,mul_one,Real.norm_of_nonneg (inv_pos.mpr hv).le,
    inv_inv,smul_inv_smul₀ hv.ne']
end P21481

import P21481.HeightAntitoneOfMoment
import P21481.HeightRatioOfStationary
import Mathlib.Analysis.Calculus.MeanValue
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped Pointwise

omit [MeasurableSpace E] [BorelSpace E] in
theorem scaled_projection_subset (W : Submodule ℝ E) (K L : NonemptyCompacts E)
    (hc : Convex ℝ (L : Set E)) {r s : ℝ} (hr : 0 < r)
    (he : ∀ θ ∈ W, ‖θ‖ = 1 → bodyGain K θ 0 / r ≤ bodyGain L θ 0 / s) :
    r⁻¹ • (W.orthogonalProjectionOnto '' (K : Set E)) ⊆
      s⁻¹ • (W.orthogonalProjectionOnto '' (L : Set E)) := by
  let P := W.orthogonalProjectionOnto
  let S := (fun y => s⁻¹ • P y) '' (L : Set E)
  have hS : IsCompact S := L.isCompact.image (by fun_prop)
  have hconv : Convex ℝ S := hc.linear_image (s⁻¹ • P.toLinearMap)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_contra hn
  have hout : r⁻¹ • P x ∉ S := by
    rintro ⟨y,hy,heq⟩
    exact hn ⟨P y,⟨y,hy,rfl⟩,heq⟩
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point hconv hS.isClosed hout
  let z := (InnerProductSpace.toDual ℝ W).symm f
  have hz (q : W) : ⟪q,z⟫ = f q := by
    rw [real_inner_comm z q,InnerProductSpace.toDual_symm_apply]
  have hz' (y : E) : ⟪y,(z:E)⟫ = f (P y) := by
    rw [← hz,← W.inner_orthogonalProjectionOnto_eq_of_mem_right z y]
  obtain ⟨y,hy,hy'⟩ := (bodyGain_greatest L (z:E) 0).1
  have hlt := (hf _ ⟨y,hy,rfl⟩).trans hb
  change f (s⁻¹ • P y) < f (r⁻¹ • P x) at hlt
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← hz',← hz'] at hlt
  have hp : 0 < ‖(z:E)‖ := norm_pos_iff.mpr (by intro h0; simp [h0] at hlt)
  have h := he (‖(z:E)‖⁻¹ • (z:E)) (W.smul_mem _ z.property)
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
  rw [bodyGain_radial K _ (by positivity),bodyGain_radial L _ (by positivity),sub_zero,sub_zero,
    mul_div_assoc,mul_div_assoc] at h
  have hle := le_of_mul_le_mul_left h (inv_pos.mpr hp)
  have hx' : ⟪x,(z:E)⟫ - 0 ≤ bodyGain K (z:E) 0 := (bodyGain_greatest K _ 0).2 ⟨_,hx,rfl⟩
  change ⟪y,(z:E)⟫ - 0 = _ at hy'
  rw [sub_zero] at hx' hy'
  rw [← hy'] at hle
  have hi := (div_le_div_of_nonneg_right hx' hr.le).trans hle
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm _ r⁻¹,mul_comm _ s⁻¹] at hi
  exact hlt.not_ge hi

end P21481

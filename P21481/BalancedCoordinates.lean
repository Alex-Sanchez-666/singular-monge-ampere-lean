import P21481.PairedCoordinates
import P21481.PairedVolume
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem balanced_coordinates (T : E ≃ₗ[ℝ] E) (hd : 0 < Module.finrank ℝ E) :
    let t := (volumeFactor T ^ 2) ^ ((Module.finrank ℝ E : ℝ)⁻¹)
    0 < t ∧ ∃ L : E ≃ₗ[ℝ] E, volumeFactor L = volumeFactor T ∧
      ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫ := by
  intro t
  have hv := volumeFactor_pos T
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨L,_,hp,_⟩ := paired_coordinates T ht one_pos
  have he := paired_volume L T ht hp
  unfold t at he
  rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne',pow_two] at he
  refine ⟨ht,L,mul_left_cancel₀ hv.ne' he,?_⟩
  intro x y
  rw [real_inner_comm,hp,real_inner_comm x y]

end P21481

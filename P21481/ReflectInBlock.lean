import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import P21481.OrderedBlocks
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem equal_complement_norm (V : Submodule ℝ E) {x y : E}
    (h : ‖x‖ = ‖y‖) (hp : ‖V.starProjection x‖ = ‖V.starProjection y‖) :
    ‖Vᗮ.starProjection x‖ = ‖Vᗮ.starProjection y‖ := by
  have hs (w : E) : ‖w‖^2 = ‖V.starProjection w‖^2 + ‖Vᗮ.starProjection w‖^2 :=
    V.norm_sq_eq_add_norm_sq_projection w
  have hx := hs x
  rw [h,hp] at hx
  nlinarith [hs y,norm_nonneg (Vᗮ.starProjection x),norm_nonneg (Vᗮ.starProjection y)]

theorem reflect_in_block (V : Submodule ℝ E) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (h : ‖x‖ = ‖y‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R x = y ∧ (∀ z ∈ Vᗮ, R z = z) ∧
      (∀ w, ‖V.starProjection (R w)‖ = ‖V.starProjection w‖) ∧
      (∀ w, ‖Vᗮ.starProjection (R w)‖ = ‖Vᗮ.starProjection w‖) := by
  let K := Submodule.span ℝ {x-y}
  have hk : K ≤ V := Submodule.span_le.mpr (singleton_subset_iff.mpr (V.sub_mem hx hy))
  let R := Kᗮ.reflection
  have hf (z : E) (hz : z ∈ Vᗮ) : R z = z :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.orthogonal_le hk hz)
  have hz (w : E) : Vᗮ.starProjection (R w) = Vᗮ.starProjection w := by
    have h0 : Vᗮ.starProjection (K.starProjection w) = 0 := by
      rw [V.starProjection_orthogonal_val,V.starProjection_eq_self_iff.mpr
        (hk (K.starProjection_apply_mem w)),sub_self]
    unfold R
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_apply,map_neg,map_sub,
      map_nsmul,h0,smul_zero,zero_sub,neg_neg]
  refine ⟨R,Submodule.reflection_sub h,hf,?_,fun w => congrArg norm (hz w)⟩
  intro w
  simpa only [Submodule.orthogonal_orthogonal] using
    equal_complement_norm Vᗮ (R.norm_map w) (congrArg norm (hz w))

end P21481

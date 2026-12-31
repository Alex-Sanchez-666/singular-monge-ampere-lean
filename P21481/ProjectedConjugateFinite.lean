import P21481.SublinearConjugateFinite
import P21481.FiberPush
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace


omit [MeasurableSpace E] [BorelSpace E] in
theorem projected_conjugate_finite {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) {G : W → ℝ}
    (hf : ∀ y ∈ heightDomain B, limitHeight B y = G (T (W.orthogonalProjectionOnto y)))
    {C γ : ℝ} (hC : 0 < C) (hg : γ < 1) (hg0 : 0 ≤ γ)
    (hr : ∀ v : ℝ, 1 ≤ v → (B v : Set E) ⊆ closedBall 0 (C * v ^ γ)) :
    FiniteConjugate ((T ∘ W.orthogonalProjectionOnto) '' heightDomain B) G := by
  let L := T.toContinuousLinearEquiv.toContinuousLinearMap
  refine sublinear_conjugate_finite ?_ (mul_nonneg (norm_nonneg L) hC.le) hg hg0 ?_
  · rintro _ ⟨y,hy,rfl⟩
    rw [Function.comp_apply,← hf y hy]
    obtain ⟨t,ht',hy'⟩ := hy
    exact height_layer_floor B hm ht' (interior_subset hy') (Or.inl rfl)
  rintro v hv _ ⟨y,hy,rfl⟩ h
  have hv' := zero_lt_one.trans_le hv
  have hy' := (limit_height_mem_iff hm hv' (ht v hv') hy).mpr ((hf y hy).le.trans h)
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((W.norm_orthogonalProjectionOnto_apply_le y).trans (mem_closedBall_zero_iff.mp (hr v hv hy')))
    (norm_nonneg L))

end P21481

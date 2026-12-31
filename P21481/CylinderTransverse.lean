import P21481.AxisStretch
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open scoped InnerProductSpace

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_transverse_bound (Q : E →L[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x - (LinearMap.ker Q.toLinearMap).starProjection x‖ ≤ C * ‖Q x‖ := by
  let K := LinearMap.ker Q.toLinearMap
  let F := Q.toLinearMap.comp Kᗮ.subtype
  have hk : LinearMap.ker F = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h : (x:E) ∈ K := hx
    exact Subtype.ext (show (x:E) ∈ (⊥ : Submodule ℝ E) from
      K.isCompl_orthogonal.disjoint.le_bot (show (x:E) ∈ K ⊓ Kᗮ from ⟨h,x.property⟩))
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective hk
  let T := G.toContinuousLinearMap
  refine ⟨‖T‖,T.opNorm_nonneg,fun x => ?_⟩
  let y : Kᗮ := ⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x⟩
  have hz : Q (K.starProjection x) = 0 := (K.orthogonalProjectionOnto x).property
  have he : F y = Q x := by
    change Q (x - K.starProjection x) = _
    rw [map_sub,hz,sub_zero]
  have ht : T (Q x) = y := by
    rw [← he]
    exact LinearMap.congr_fun hG y
  have h := T.le_opNorm (Q x)
  rw [ht] at h
  exact h
end P21481

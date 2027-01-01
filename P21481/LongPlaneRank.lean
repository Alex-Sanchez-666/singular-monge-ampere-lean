import P21481.LongProjectionBound
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem long_plane_rank {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E) (k : Fin d) :
    Module.finrank ℝ (longPlane v k.val) = k.val := by
  let u := Fin.castLEEmb k.isLt.le
  let V := Submodule.span ℝ (range (v ∘ u))
  have he : shortSpace v k.val = Vᗮ := by
    ext x
    constructor
    · intro hx
      have ht : V ≤ LinearMap.ker (innerSL ℝ x).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change ⟪x,v (u j)⟫ = 0
        rw [real_inner_comm]
        exact hx _ j.isLt
      exact (V.mem_orthogonal' x).mpr fun _ hv => ht hv
    intro hx i hi
    exact (V.mem_orthogonal x).mp hx _ (Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩)
  rw [longPlane,he,Submodule.orthogonal_orthogonal]
  simpa [V] using finrank_span_eq_card (v.orthonormal.linearIndependent.comp u u.injective)

theorem nearby_plane_rank_le (V W : Submodule ℝ E)
    (h : dist V.starProjection W.starProjection < 1) :
    Module.finrank ℝ V ≤ Module.finrank ℝ W := by
  let f := W.orthogonalProjectionOnto.toLinearMap.comp V.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hw : W.starProjection x = 0 := congrArg W.subtype hx
  have hv : V.starProjection x = x := V.starProjection_mem_subspace_eq_self x
  rw [dist_eq_norm] at h
  have ht := (V.starProjection - W.starProjection).le_opNorm (x:E)
  change ‖V.starProjection x - W.starProjection x‖ ≤ _ at ht
  rw [hv,hw,sub_zero] at ht
  have hp : 0 < ‖(x:E)‖ := norm_pos_iff.mpr (by exact_mod_cast hne)
  exact ht.not_gt (mul_lt_of_lt_one_left hp h)

end P21481

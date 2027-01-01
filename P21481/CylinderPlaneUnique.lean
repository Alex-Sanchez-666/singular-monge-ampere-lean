import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem cylinder_base_projection (V : Submodule ℝ E) (J : Set Vᗮ) :
    Vᗮ.orthogonalProjectionOnto '' ((V : Set E) + Vᗮ.subtype '' J) = J := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    have ho : x ∈ Vᗮᗮ := by simpa using hx
    change Vᗮ.orthogonalProjectionOnto (x + (y:E)) ∈ J
    rwa [map_add,Vᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal ho,
      zero_add,Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self]
  intro hz
  exact ⟨z,⟨0,V.zero_mem,_,⟨z,hz,rfl⟩,zero_add _⟩,
    Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self z⟩

theorem cylinder_base_closure (V : Submodule ℝ E) {J : Set Vᗮ} (hj : IsCompact J)
    {S : Set E} (he : closure S = (V : Set E) + Vᗮ.subtype '' J) :
    closure (Vᗮ.orthogonalProjectionOnto '' S) = J := by
  have h : Vᗮ.orthogonalProjectionOnto '' closure S = J := by
    rw [he,cylinder_base_projection]
  apply Subset.antisymm
  · exact closure_minimal ((image_mono subset_closure).trans h.subset) hj.isClosed
  exact h.symm.subset.trans
    (image_closure_subset_closure_image Vᗮ.orthogonalProjectionOnto.continuous)

theorem cylinder_plane_le (V W : Submodule ℝ E) {J : Set Vᗮ} {K : Set Wᗮ}
    (hj : J.Nonempty) (hk : IsCompact K)
    (he : (V : Set E) + Vᗮ.subtype '' J ⊆ (W : Set E) + Wᗮ.subtype '' K) :
    V ≤ W := by
  obtain ⟨z,hz⟩ := hj
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  intro x hx
  let P := Wᗮ.orthogonalProjectionOnto
  have h (t : ℝ) : ‖P (t • x + (z:E))‖ ≤ R := by
    apply mem_closedBall_zero_iff.mp
    apply hR
    rw [← cylinder_base_projection W K]
    exact ⟨_,he ⟨_,V.smul_mem t hx,_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  have hzero : P x = 0 := by
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    let t := (R + ‖P z‖ + 1) / ‖P x‖
    have ht : 0 < t := by
      have hr := (norm_nonneg _).trans (h 0)
      unfold t
      positivity
    have hh := h t
    rw [map_add,map_smul] at hh
    have ha := norm_sub_le (t • P x + P z) (P z)
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ht.le] at ha
    unfold t at ha
    rw [div_mul_cancel₀ _ hp.ne'] at ha
    linarith
  have hz' : Wᗮ.starProjection x = 0 := congrArg Wᗮ.subtype hzero
  rw [W.starProjection_orthogonal_val] at hz'
  exact W.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz').symm

theorem cylinder_plane_unique (V W : Submodule ℝ E) {J : Set Vᗮ} {K : Set Wᗮ}
    (hj : IsCompact J) (hn : J.Nonempty) (hk : IsCompact K) (hm : K.Nonempty)
    (he : (V : Set E) + Vᗮ.subtype '' J = (W : Set E) + Wᗮ.subtype '' K) :
    V = W :=
  le_antisymm (cylinder_plane_le V W hn hk he.subset) (cylinder_plane_le W V hm hj he.symm.subset)

end P21481

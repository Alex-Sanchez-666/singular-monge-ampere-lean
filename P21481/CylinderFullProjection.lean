import P21481.TranslateFullProjection
import P21481.SectionInteriorRank
import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cylinder_of_full_projection (V : Submodule ℝ E) {D : Set E}
    (hc : Convex ℝ D) (hi : (interior D).Nonempty)
    (hp : ∀ v : V, ∃ y ∈ D, V.orthogonalProjectionOnto y = v)
    {R : ℝ} (hr : 0 < R) (hb : ∀ y ∈ D, ‖y - V.starProjection y‖ ≤ R) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' D)
    IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure D = (V : Set E) + Vᗮ.subtype '' J ∧ J = Vᗮ.subtype ⁻¹' closure D := by
  intro J
  have htr {x : E} (hx : x ∈ closure D) (v : V) :=
    translate_of_full_projection V hc hp hr hb hx v
  have hproj {x : E} (hx : x ∈ closure D) : Vᗮ.starProjection x ∈ closure D := by
    rw [V.starProjection_orthogonal_val,sub_eq_add_neg]
    exact htr hx (-(V.orthogonalProjectionOnto x))
  have hclosed : IsClosed (Vᗮ.subtype ⁻¹' closure D) :=
    isClosed_closure.preimage Vᗮ.subtype.continuous_of_finiteDimensional
  have he : J = Vᗮ.subtype ⁻¹' closure D := by
    apply Subset.antisymm
    · apply closure_minimal _ hclosed
      rintro _ ⟨x,hx,rfl⟩
      exact hproj (subset_closure hx)
    intro z hz
    have h : Vᗮ.orthogonalProjectionOnto z ∈ J :=
      image_closure_subset_closure_image Vᗮ.orthogonalProjectionOnto.continuous
        (mem_image_of_mem _ (show (z:E) ∈ closure D from hz))
    have hid : Vᗮ.orthogonalProjectionOnto z = z := Subtype.ext
      (Vᗮ.starProjection_eq_self_iff.mpr z.property)
    rwa [hid] at h
  refine ⟨?_,?_,?_,?_,he⟩
  · apply (isCompact_closedBall (0:Vᗮ) R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖Vᗮ.starProjection x‖ ≤ _
    rw [V.starProjection_orthogonal_val]
    exact hb x hx
  · rw [he]
    exact hc.closure.linear_preimage Vᗮ.subtype
  · obtain ⟨x,hx⟩ := hi
    let g : Vᗮ → E := fun z => (z:E) + V.starProjection x
    have ho : IsOpen (g ⁻¹' interior D) :=
      isOpen_interior.preimage (Vᗮ.subtype.continuous_of_finiteDimensional.add continuous_const)
    have hs : g ⁻¹' interior D ⊆ J := by
      intro z hz
      rw [he]
      have h := htr (subset_closure (interior_subset (show g z ∈ interior D from hz)))
        (-(V.orthogonalProjectionOnto x))
      change (z:E) + V.starProjection x + -(V.starProjection x) ∈ closure D at h
      rw [add_neg_cancel_right] at h
      exact h
    refine ⟨Vᗮ.orthogonalProjectionOnto x,interior_maximal hs ho ?_⟩
    change Vᗮ.starProjection x + V.starProjection x ∈ interior D
    rwa [V.starProjection_orthogonal_val,sub_add_cancel]
  apply Subset.antisymm
  · intro x hx
    refine ⟨V.starProjection x,V.starProjection_apply_mem x,Vᗮ.starProjection x,
      ⟨Vᗮ.orthogonalProjectionOnto x,?_,rfl⟩,?_⟩
    · rw [he]
      exact hproj hx
    change V.starProjection x + Vᗮ.starProjection x = x
    rw [V.starProjection_orthogonal_val,add_comm,sub_add_cancel]
  rintro _ ⟨v,hv,_,⟨z,hz,rfl⟩,rfl⟩
  rw [he] at hz
  change v + (z:E) ∈ closure D
  rw [add_comm]
  exact htr hz ⟨v,hv⟩

end P21481

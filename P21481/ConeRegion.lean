import P21481.ConeWall
import P21481.ShearTilt
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

/-- Build the nonempty open comparison region from a stopping point and
an upper bound for the sheared potential on the closed cone. -/
theorem cone_region {D : Set E} {u : E → ℝ} {c e : E} {b v r : ℝ}
    (he : ‖e‖ = 1) (hc : ‖c‖ ≤ r) (hb : 3*r < b) (hb1 : 1 ≤ b)
    (hn : ∀ z ∈ D, 0 ≤ u z) (hu : ContinuousOn u D)
    (hi : closedBall c 1 ⊆ sectionAt D u 1)
    (ho : sectionAt D u 1 ⊆ closedBall c r)
    (hstop : c + (8*b) • e ∈ sectionAt D u v) (S : E ≃ₗ[ℝ] E)
    (hd : closedCone b v e ⊆ D) (hs : MapsTo S (closedCone b v e) D)
    (hval : ∀ x ∈ closedCone b v e,
      tiltedValue u c (S x) ≤ tiltedValue u c x / 2 + 1 + ⟪e,x⟫) :
    ∃ G : Set E, IsOpen G ∧ G.Nonempty ∧ (0:E) ∉ G ∧ IsCompact (closure G) ∧
      closure G ⊆ closedCone b v e ∧
      (∀ x ∈ G, u x < u (S x) + ⟪shearTilt S c e b,x⟫ + (-1)) ∧
      (∀ x ∈ frontier G, u (S x) + ⟪shearTilt S c e b,x⟫ + (-1) ≤ u x) := by
  let O := compressionCone b v e
  let W := fun x => u (S x) + ⟪shearTilt S c e b,x⟫ + (-1)
  let G := {x ∈ O | u x < W x}
  have hsub : O ⊆ closedCone b v e := subset_closure.trans (cone_closure b v e)
  have hgo : IsOpen G := by
    apply strict_comparison_open (compressionCone_open b v e) (hu.mono (hsub.trans hd))
    have hS : Continuous S := S.toLinearMap.continuous_of_finiteDimensional
    exact ((hu.comp hS.continuousOn (fun _ hx => hs (hsub hx))).add
      (continuous_const.inner continuous_id).continuousOn).add continuousOn_const
  have hcl : closure G ⊆ closedCone b v e :=
    (closure_mono (show G ⊆ O from fun _ hx => hx.1)).trans (cone_closure b v e)
  have hwall (x : E) (hx : x ∈ D) (hout : x ∉ O) :
      tiltedValue u c x/2 + (b+1)*⟪e,x⟫ ≤ tiltedValue u c x :=
    cone_wall hb1 (norm_nonneg x) (tilted_norm hi x hx) (stop_lower hstop x hx) hout
  refine ⟨G,hgo,?_,?_,?_,hcl,fun _ hx => hx.2,?_⟩
  · obtain ⟨x,hx,hlt⟩ := tilted_witness he hc hb hn ho
    have hpos := (norm_nonneg x).trans (tilted_norm hi x hx)
    have hq : 0 < ⟪e,x⟫ := by
      by_contra! h
      nlinarith
    have hxo : x ∈ O := by
      by_contra hh
      linarith [hwall x hx hh]
    have hpos' := (norm_nonneg _).trans (tilted_norm hi (S x) (hs (hsub hxo)))
    refine ⟨x,hxo,?_⟩
    unfold W
    linarith [shear_difference S u c e x b]
  · intro h
    have hh : ‖(0:E)‖ < 4*b*⟪e,(0:E)⟫ := h.1.1
    simp at hh
  · apply (isCompact_closedBall (0:E) v).of_isClosed_subset isClosed_closure
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (hcl hx).1.trans (hcl hx).2
  intro x hx
  have hxc := hcl hx.1
  by_cases hxo : x ∈ O
  · exact le_of_not_gt (fun h => hx.2 (hgo.interior_eq.symm ▸ (show x ∈ G from ⟨hxo,h⟩)))
  linarith [hwall x (hd hxc) hxo,hval x hxc,shear_difference S u c e x b]
end P21481

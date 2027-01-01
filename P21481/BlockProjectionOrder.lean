import P21481.ReflectInBlock
import P21481.RadialOrderOnSpheres
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem block_orbit (V : Submodule ℝ E) {x y : E} (h : ‖x‖ = ‖y‖)
    (hp : ‖V.starProjection x‖ = ‖V.starProjection y‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R x = y ∧ ∀ w, ‖V.starProjection (R w)‖ = ‖V.starProjection w‖ := by
  obtain ⟨R,hr,hz,hr',_⟩ := reflect_in_block V (V.starProjection_apply_mem x)
    (V.starProjection_apply_mem y) hp
  obtain ⟨T,ht,hx,_,ht'⟩ := reflect_in_block Vᗮ (Vᗮ.starProjection_apply_mem x)
    (Vᗮ.starProjection_apply_mem y) (equal_complement_norm V h hp)
  simp only [Submodule.orthogonal_orthogonal] at hx ht'
  refine ⟨R.trans T,?_,fun w => (ht' (R w)).trans (hr' w)⟩
  change T (R x) = y
  calc
    _ = T (R (V.starProjection x + Vᗮ.starProjection x)) := by
      rw [Submodule.starProjection_add_starProjection_orthogonal]
    _ = y := by
      rw [map_add,hr,hz _ (Vᗮ.starProjection_apply_mem x),map_add,
        hx _ (V.starProjection_apply_mem y),ht,Submodule.starProjection_add_starProjection_orthogonal]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem block_projection_order (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) {S : Set E} {u : E → ℝ} {H : ℝ}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) (hc : ConvexOn ℝ S u)
    (hu : ContinuousOn u (closure S)) (hm : ∀ x ∈ S, u x ≤ H)
    (hf : ∀ x ∈ frontier S, u x = H)
    (he : ∀ A ⊆ S, MeasurableSet A → μ (slopeImage S u A) = singularRadialMeasure μ A)
    (hs : ∀ x ∈ S, ∀ y, ‖y‖ = ‖x‖ → ‖V.starProjection y‖ ≤ ‖V.starProjection x‖ → y ∈ S)
    (hr : ∀ R : E ≃ₗᵢ[ℝ] E, R ⁻¹' S = S → ∀ x ∈ S, u (R x) = u x)
    {x y : E} (hx : x ∈ S) (hy : ‖y‖ = ‖x‖)
    (hl : ‖V.starProjection y‖ ≤ ‖V.starProjection x‖) : u y ≤ u x := by
  refine radial_order_on_spheres μ ho hb hc hu hm hf he
    V.starProjection.continuous.norm hs ?_ hx hy hl
  intro a ha b hab hV
  obtain ⟨R,hR,hp⟩ := block_orbit V hab.symm hV.symm
  have hi : R ⁻¹' S = S := by
    ext w
    exact ⟨fun hw => hs (R w) hw w (R.norm_map w).symm (hp w).ge,
      fun hw => hs w hw (R w) (R.norm_map w) (hp w).le⟩
  rw [← hR,hr R hi a ha]

end P21481

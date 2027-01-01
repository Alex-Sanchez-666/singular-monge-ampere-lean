import P21481.BlockProjectionOrder
import P21481.CenteredRadialDirichlet
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ordered_block_dirichlet (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : AlexandrovDirichlet μ) (hp : AlexandrovZeroComparison μ)
    (V : Submodule ℝ E) {S : Set E} (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hc : Convex ℝ S) (hz : (0:E) ∈ S)
    (hs : ∀ x ∈ S, ∀ y, ‖y‖ = ‖x‖ → ‖V.starProjection y‖ ≤ ‖V.starProjection x‖ → y ∈ S) :
    ∃ (u : E → ℝ) (H : ℝ), 0 ≤ H ∧ ConvexOn ℝ S u ∧ ContinuousOn u (closure S) ∧
      u 0 = 0 ∧ (∀ x ∈ S, 0 ≤ u x ∧ u x ≤ H) ∧ (∀ x ∈ frontier S, u x = H) ∧
      (∀ A ⊆ S, MeasurableSet A → μ (slopeImage S u A) = singularRadialMeasure μ A) ∧
      (∀ x ∈ V, ∀ z ∈ Vᗮ, ∀ y ∈ V, ∀ w ∈ Vᗮ, ‖x‖ = ‖y‖ → ‖z‖ = ‖w‖ →
        x+z ∈ S → y+w ∈ S → u (x+z) = u (y+w)) ∧
      ∀ x ∈ V, ∀ z ∈ Vᗮ, ‖x‖ = ‖z‖ → x ∈ S → u z ≤ u x := by
  have hn (x : E) : -x ∈ S ↔ x ∈ S := by
    exact ⟨fun h => hs _ h x (norm_neg x).symm (by simp),
      fun h => hs _ h (-x) (norm_neg x) (by simp)⟩
  obtain ⟨u,H,hH,hv,hu,h0,hb',hf,hr,hm⟩ := centered_radial_dirichlet μ hd hp ho hb hc hz hn
  have hle (x : E) (hx : x ∈ S) (y : E) (h : ‖y‖ = ‖x‖)
      (h' : ‖V.starProjection y‖ ≤ ‖V.starProjection x‖) :=
    block_projection_order μ V ho hb hv hu (fun _ h => (hb' _ h).2) hf hm hs hr hx h h'
  have hzero (z : E) (hz : z ∈ Vᗮ) : V.starProjection z = 0 := by
    have h := Vᗮ.starProjection_eq_self_iff.mpr hz
    rw [V.starProjection_orthogonal_val] at h
    exact sub_eq_self.mp h
  refine ⟨u,H,hH,hv,hu,h0,hb',hf,hm,?_,?_⟩
  · intro x hx z hz y hy w hw he he' h1 h2
    have heq : ‖x+z‖ = ‖y+w‖ := by
      have hs' (a b : E) (ha : a ∈ V) (hb : b ∈ Vᗮ) :
          ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 := by
        rw [norm_add_sq_real,show ⟪a,b⟫ = 0 from (Submodule.mem_orthogonal V b).mp hb a ha]
        ring
      have h := hs' x z hx hz
      rw [he,he'] at h
      nlinarith [hs' y w hy hw,norm_nonneg (x+z),norm_nonneg (y+w)]
    have heq' : ‖V.starProjection (x+z)‖ = ‖V.starProjection (y+w)‖ := by
      rw [map_add,map_add,hzero z hz,hzero w hw,add_zero,add_zero,
        V.starProjection_eq_self_iff.mpr hx,V.starProjection_eq_self_iff.mpr hy,he]
    exact le_antisymm (hle _ h2 _ heq heq'.le) (hle _ h1 _ heq.symm heq'.ge)
  intro x _ z hz he h1
  exact hle x h1 z he.symm (by rw [hzero z hz,norm_zero]; exact norm_nonneg _)

end P21481

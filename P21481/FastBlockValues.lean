import P21481.FastDomain
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] {μ : Measure E} {V : Submodule ℝ E} {D : Set E} {u : E → ℝ}
    {H : ℝ}

theorem FastDomain.block_values (f : FastDomain μ V D u H) :
    (∀ x ∈ V, ∀ z ∈ Vᗮ, ∀ y ∈ V, ∀ w ∈ Vᗮ, ‖x‖ = ‖y‖ → ‖z‖ = ‖w‖ →
      x+z ∈ D → y+w ∈ D → u (x+z) = u (y+w)) ∧
    ∀ x ∈ V, ∀ z ∈ Vᗮ, ‖x‖ = ‖z‖ → x ∈ D → u z ≤ u x := by
  have hle (x : E) (hx : x ∈ D) (y : E) (h : ‖y‖ = ‖x‖)
      (h' : ‖V.starProjection y‖ ≤ ‖V.starProjection x‖) := (f.order x hx y h h').2
  have hzero (z : E) (hz : z ∈ Vᗮ) : V.starProjection z = 0 := by
    have h := Vᗮ.starProjection_eq_self_iff.mpr hz
    rw [V.starProjection_orthogonal_val] at h
    exact sub_eq_self.mp h
  constructor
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

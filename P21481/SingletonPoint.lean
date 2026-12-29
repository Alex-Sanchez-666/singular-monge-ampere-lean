import P21481.SingletonDerivative
import P21481.GradientSlope
open Set Metric Filter
open scoped Topology RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ} {x m : E}

theorem singleton_at_point (ho : IsOpen D) (hc : ConvexOn ℝ D u) (hx : x ∈ D)
    (hs : slopes D u x = {m}) :
    DifferentiableAt ℝ u x ∧ gradient u x = m ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, ∀ y ∈ slopes D u z, ‖y-m‖ ≤ ε := by
  let V := (fun z => x+z) ⁻¹' D
  let v := fun z => u (x+z)
  have hV : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have hz : (0:E) ∈ V := by simpa [V] using hx
  have ha (z w : E) (a b : ℝ) (hab : a+b = 1) :
      x + (a • z + b • w) = a • (x+z) + b • (x+w) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
  have hv : ConvexOn ℝ V v := by
    constructor
    · intro z h w k a b h₁ h₂ hab
      change x + _ ∈ D
      rw [ha z w a b hab]
      exact hc.1 (show x+z ∈ D from h) (show x+w ∈ D from k) h₁ h₂ hab
    intro z h w k a b h₁ h₂ hab
    unfold v
    rw [ha z w a b hab]
    exact hc.2 (show x+z ∈ D from h) (show x+w ∈ D from k) h₁ h₂ hab
  have he (z : E) : slopes V v z = slopes D u (x+z) := by
    ext p
    constructor
    · intro h t ht
      have k := h (t-x) (by simpa [V] using ht)
      simp only [v,add_sub_cancel] at k
      rw [sub_add_eq_sub_sub]
      exact k
    intro h t ht
    simpa only [v,add_sub_add_left_eq_sub] using h (x+t) ht
  have hs' : slopes V v 0 = {m} := by rw [he,add_zero,hs]
  have hd := hasFDerivAt_of_slopes_singleton hV hz hv hs'
  have hd' : HasFDerivAt u (innerSL ℝ m) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
    simpa only [v,zero_add,add_zero] using hd
  refine ⟨hd'.differentiableAt,gradient_eq_slope ho hx hd'.differentiableAt
    (by rw [hs]; exact mem_singleton m),?_⟩
  intro ε hε
  have ht : Tendsto (fun z => z-x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun z : E => z-x) (𝓝 x) (𝓝 (x-x)) from tendsto_id.sub tendsto_const_nhds)
  filter_upwards [ht.eventually (slopes_near_singleton hV hz hv hs' hε)] with z h
  simpa only [he,add_sub_cancel] using h

theorem continuous_gradient_singletons {S : Set E} (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hsub : S ⊆ D) (hs : ∀ x ∈ S, ∃ m, slopes D u x = {m}) :
    ContinuousOn (gradient u) S := by
  intro x hx
  obtain ⟨m,hm⟩ := hs x hx
  obtain ⟨_,he,hn⟩ := singleton_at_point ho hc (hsub hx) hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hn _ (half_pos hε))]
    with z hz h
  obtain ⟨p,hp⟩ := hs z hz
  rw [dist_eq_norm,he,(singleton_at_point ho hc (hsub hz) hp).2.1]
  exact (h p (by simp [hp])).trans_lt (half_lt_self hε)
end P21481

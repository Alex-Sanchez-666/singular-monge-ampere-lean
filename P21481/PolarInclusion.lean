import P21481.Restriction
open Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A tilted minimum is attained inside the section if the tilt on the
boundary is smaller than the depth at e. This gives the polar inclusion
in the one-sided localization argument. -/
theorem polar_subset_slopes {D S : Set E} {w : E → ℝ} {e : E} {H : ℝ}
    (hc : ConvexOn ℝ D w) (hD : closure S ⊆ D)
    (hk : IsCompact (closure S)) (hw : ContinuousOn w (closure S))
    (he : e ∈ S) (hdepth : w e = -H) (hp : 0 < H)
    (hb : ∀ z ∈ frontier S, 0 ≤ w z) :
    {p | ∀ z ∈ S, ⟪p,z-e⟫ ≤ H/2} ⊆ slopeImage D w S := by
  intro p hpS
  have hcl : closure S ⊆ {z | ⟪p,z-e⟫ ≤ H/2} :=
    closure_minimal (fun z hz => hpS z hz)
      (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  have he' := subset_closure he
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ⟨e,he'⟩
    (hw.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun z => w z - ⟪p,z⟫) (closure S))
  have hi : x ∈ interior S := by
    by_contra ho
    have h := hb x ⟨hx,ho⟩
    have hh : ⟪p,x-e⟫ ≤ H/2 := hcl hx
    rw [inner_sub_right] at hh
    have hm : w x - ⟪p,x⟫ ≤ w e - ⟪p,e⟫ := hmin he'
    linarith
  refine ⟨x,interior_subset hi,?_⟩
  rw [← slopes_restrict hc hD (interior_mono subset_closure hi)]
  intro z hz
  have hm : w x - ⟪p,x⟫ ≤ w z - ⟪p,z⟫ := hmin hz
  rw [inner_sub_right]
  linarith
end P21481

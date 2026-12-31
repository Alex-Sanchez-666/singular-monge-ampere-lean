import P21481.LimitHeight
import P21481.SectionRankBound
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℕ → E → ℝ} {A : ℕ → ℝ → NonemptyCompacts E} {B : ℝ → NonemptyCompacts E}

omit [FiniteDimensional ℝ E] in
theorem height_domain_convex (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) :
    Convex ℝ (heightDomain B) := by
  intro x hx y hy a b h1 h2 he
  obtain ⟨v,hv,hx⟩ := hx
  obtain ⟨w,hw,hy⟩ := hy
  have hm := limit_section_nested u A B ha hA
  have h : 0 < max v w := hv.trans_le (le_max_left _ _)
  have hc : Convex ℝ (B (max v w) : Set E) := body_limit_convex (hA _ h) (fun i => by
    rw [ha i _ h]
    exact sectionAt_convex _ _ _)
  exact ⟨_,h,hc.interior (interior_mono (hm hv h (le_max_left _ _)) hx)
    (interior_mono (hm hw h (le_max_right _ _)) hy) h1 h2 he⟩

end P21481

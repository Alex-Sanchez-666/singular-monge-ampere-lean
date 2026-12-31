import P21481.LimitHeightTendsto
import P21481.HeightDomainConvex
import P21481.LimitHeight
import P21481.SectionRankBound
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℕ → E → ℝ} {A : ℕ → ℝ → NonemptyCompacts E} {B : ℝ → NonemptyCompacts E}

theorem limit_height_convex (hc : ∀ i, ConvexOn ℝ univ (u i)) (h0 : ∀ i, u i 0 = 0)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) :
    ConvexOn ℝ (heightDomain B) (limitHeight B) := by
  have hd := height_domain_convex ha hA
  refine ⟨hd,?_⟩
  intro x hx y hy a b h1 h2 he
  have ht := fun z (hz : z ∈ heightDomain B) => limit_height_tendsto hc h0 ha hA hz
  apply le_of_tendsto_of_tendsto (ht _ (hd hx hy h1 h2 he))
    (((ht _ hx).const_smul a).add ((ht _ hy).const_smul b))
  obtain ⟨v,hv,hx⟩ := hx
  obtain ⟨w,hw,hy⟩ := hy
  obtain ⟨r,hr,hb⟩ := eventual_section_ball ha hA hv hx
  obtain ⟨s,hs,hc'⟩ := eventual_section_ball ha hA hw hy
  filter_upwards [hb,hc'] with i hi hj
  exact (entireDual_convex (u i) (max v w)).2
    (sectionAt_mono (le_max_left _ _) (hi (mem_closedBall_self hr.le)))
    (sectionAt_mono (le_max_right _ _) (hj (mem_closedBall_self hs.le))) h1 h2 he

end P21481

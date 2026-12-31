import P21481.LimitHeight
import P21481.SectionRankBound
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℕ → E → ℝ} {A : ℕ → ℝ → NonemptyCompacts E} {B : ℝ → NonemptyCompacts E}

theorem eventual_section_ball (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {y : E} {v : ℝ} (hv : 0 < v) (hy : y ∈ interior (B v : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, closedBall y r ⊆ sectionAt univ (u i) v := by
  have hc (i : ℕ) : Convex ℝ (A i v : Set E) := by
    rw [ha i v hv]
    exact sectionAt_convex _ _ _
  simpa only [ha _ v hv] using eventual_body_inner_ball (hA v hv) hc hy

theorem eventual_section_ranks (hc : ∀ i, ConvexOn ℝ univ (u i)) (h0 : ∀ i, u i 0 = 0)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {y : E} (hy : y ∈ heightDomain B) :
    ∃ M : ℝ, ∀ᶠ i in atTop, ∃ x, y ∈ slopes univ (u i) x ∧ ‖x‖ ≤ M := by
  obtain ⟨v,hv,hi⟩ := hy
  obtain ⟨r,hr,hh⟩ := eventual_section_ball ha hA hv hi
  refine ⟨v/r,?_⟩
  filter_upwards [hh] with i hb
  have hy' := mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds y hr) hb)
  obtain ⟨x,hx⟩ := section_interior_has_rank (hc i) (h0 i) hy'
  exact ⟨x,hx,section_rank_bound (h0 i) hv hr hb hx⟩

end P21481

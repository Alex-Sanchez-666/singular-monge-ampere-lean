import P21481.CompactDiameter
import P21481.ScalarSectionRadius
import P21481.ProjectedScaleTransfer
import P21481.SectionFunctionalScale
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem scalar_section_bound (A : ℕ → NonemptyCompacts E) {B : NonemptyCompacts E}
    (h : Tendsto A atTop (𝓝 B)) (h0 : ∀ i, (0:E) ∈ (A i : Set E)) :
    ∃ C : ℝ, ∀ i, (A i : Set E) ⊆ closedBall 0 C := by
  have hd := (compact_diam_continuous.tendsto B).comp h
  obtain ⟨C,hC⟩ := hd.bddAbove_range
  refine ⟨C,fun i x hx => mem_closedBall.mpr ?_⟩
  exact (dist_le_diam_of_mem (A i).isCompact.isBounded hx (h0 i)).trans (hC ⟨i,rfl⟩)

theorem scalar_convex {u : E → ℝ} (hc : ConvexOn ℝ univ u) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ univ (fun x => u (s • x) / t) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_add,smul_comm s a,smul_comm s b,smul_eq_mul]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (hc.2 (mem_univ _) (mem_univ _) ha hb hab) ht.le

end P21481

import P21481.LateFamilyCompact
import P21481.EntirePotential
import P21481.EntireSectionJohn
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

theorem EntirePotential.section_diameter_positive (u : EntirePotential μ)
    {ε : ℝ} (hε : ε ≤ 1/2) (hp : u.Pinched ε) (r : ℝ) (hr : 0 < r) :
    0 < diam (sectionAt univ u.f r) := by
  obtain ⟨L,a,ha,_⟩ := entire_section_john μ hr hε u.convex u.nonneg (by
    intro A hA
    rw [← u.mass A hA]
    exact (hp A hA).1)
  obtain ⟨e,he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  have hk := sectionAt_isCompact one_pos hr.le (subset_univ _)
    ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  apply Metric.diam_pos _ hk.isBounded
  have hmem : a + e ∈ closedBall a 1 := by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,he]
  refine ⟨L (a+e),ha hmem,L a,ha (mem_closedBall_self zero_le_one),?_⟩
  intro h
  have he0 : e = 0 := add_left_cancel ((L.injective h).trans (add_zero a).symm)
  simp [he0] at he

theorem lateFamily_nonempty (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ}
    (hε : ∀ i, ε i ≤ 1/2) (hp : ∀ i, (u i).Pinched (ε i))
    {U : ℕ → Set (E → ℝ)} (hu : ∀ i, (u i).f ∈ U i)
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) : (lateFamily U s).Nonempty := by
  let t := fun i : ℕ => ((i:ℝ)+1)*s i
  have ht (i : ℕ) : 0 < t i := mul_pos (by positivity) (hs i)
  choose A hA using fun i => physical_chart_exists (ht i) (u i).nonneg
    ((u i).section_diameter_positive (hε i) (hp i))
  obtain ⟨B,φ,hφ,hB⟩ := physical_chart_subseq (A:=A) (fun i => ⟨_,_,hA i⟩)
  have hh : Tendsto (fun i => t i / s i) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro i
    unfold t
    rw [mul_div_cancel_right₀ _ (hs i).ne']
    linarith
  exact ⟨B,lateFamily_of_sequence (i:=φ) (f:=fun i => (u (φ i)).f) (t:=t ∘ φ)
    hφ.tendsto_atTop (hh.comp hφ.tendsto_atTop) (fun n => hu (φ n)) (fun n => hA (φ n)) hB⟩

end P21481

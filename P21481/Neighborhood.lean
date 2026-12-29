import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import P21481.ConvexRegions

/-!
# Open neighborhoods of the median and local measure comparison

Compact subgradient regions eventually lie in every open neighborhood
of the zero fiber. Bounds on measurable subsets of a measurable
neighborhood extend to every subset by comparison of restricted measures.
-/

namespace P21481

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Small subgradient regions lie in every open neighborhood of the
zero-rank subdifferential. -/
theorem slopes_in_open {u : E → ℝ} {O : Set E}
    (hc : ConvexOn ℝ (ball (0 : E) 1) u)
    (hO : IsOpen O) (hK : slopes (ball 0 1) u 0 ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      slopeRegion (slopes (ball 0 1) u) r ⊆ O := by
  obtain ⟨hcompact, _, hlimit⟩ := unitBall_regions hc
  have hzero := hcompact 0 (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
  rw [slopeRegion_zero] at hzero
  obtain ⟨ε, hε, hthick⟩ := hzero.1.exists_thickening_subset_open hO hK
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimit ε hε
  let r := min (1 / 2 : ℝ) (δ / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hcr := hcompact r ⟨hr.le, hr1⟩
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hcr.2 hzero.2
    hcr.1.isBounded hzero.1.isBounded
  have hdist : hausdorffDist (slopeRegion (slopes (ball 0 1) u) r)
      (slopes (ball 0 1) u 0) < ε := by
    have hd' := hd (show r ∈ Ici (0 : ℝ) from hr.le)
      (show dist r 0 < δ by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hd'
  refine ⟨r, hr, hr1, ?_⟩
  intro y hy
  apply hthick
  apply (mem_thickening_iff_infDist_lt hzero.2).mpr
  exact (infDist_le_hausdorffDist_of_mem hy hfin).trans_lt hdist

/-- Local Borel-set bounds compare the restricted measures themselves. -/
theorem local_measure_comparison_restrict
    {α : Type*} [MeasurableSpace α] {P μ : Measure α}
    {O : Set α} {c C : ℝ} (hO : MeasurableSet O)
    (h : ∀ A : Set α, MeasurableSet A → A ⊆ O →
      ENNReal.ofReal c * μ A ≤ P A ∧ P A ≤ ENNReal.ofReal C * μ A) :
    ENNReal.ofReal c • μ.restrict O ≤ P.restrict O ∧
      P.restrict O ≤ ENNReal.ofReal C • μ.restrict O := by
  constructor
  · apply Measure.le_iff.mpr
    intro A hA
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    exact (h (A ∩ O) (hA.inter hO) inter_subset_right).1
  · apply Measure.le_iff.mpr
    intro A hA
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    exact (h (A ∩ O) (hA.inter hO) inter_subset_right).2

/-- The same local comparison holds for every subset of the neighborhood,
including sets measurable only in the completed probability measure. -/
theorem local_measure_comparison_all_sets
    {α : Type*} [MeasurableSpace α] {P μ : Measure α}
    {O : Set α} {c C : ℝ} (hO : MeasurableSet O)
    (h : ∀ A : Set α, MeasurableSet A → A ⊆ O →
      ENNReal.ofReal c * μ A ≤ P A ∧ P A ≤ ENNReal.ofReal C * μ A)
    {A : Set α} (hA : A ⊆ O) :
    ENNReal.ofReal c * μ A ≤ P A ∧ P A ≤ ENNReal.ofReal C * μ A := by
  obtain ⟨hl, hu⟩ := local_measure_comparison_restrict hO h
  have hlA := hl A
  have huA := hu A
  simpa only [Measure.smul_apply, smul_eq_mul,
    Measure.restrict_eq_self μ hA, Measure.restrict_eq_self P hA] using And.intro hlA huA

end P21481

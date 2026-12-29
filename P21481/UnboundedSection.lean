import P21481.Central
import P21481.Sections
open Set MeasureTheory Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

theorem unbounded_section_quotient (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} (hf : ¬ ∃ A T : ℝ, 0 < A ∧ 0 < T ∧
      ∀ t ∈ Icc 0 T, ∀ p ∈ sectionAt D u t, ‖p‖ ^ (d+1) ≤ A*t)
    {R T : ℝ} (hr : 0 < R) (hD : closedBall (0:E) R ⊆ D) (hT : 0 < T) :
    ∀ M : ℝ, ∃ t ∈ Ioc 0 T, M*t < diam (sectionAt (closedBall (0:E) R) u t)^(d+1) := by
  intro M
  by_contra! h
  refine hf ⟨max M 1,T,lt_max_of_lt_right zero_lt_one,hT,?_⟩
  intro t ht p hp
  rcases ht.1.eq_or_lt with h0|h0
  · subst t
    rw [sectionAt_zero hu,normalized_singleton ho hc hu hn hma,mem_singleton_iff] at hp
    simp [hp]
  have hk := sectionAt_isCompact hr h0.le (Subset.refl _) ((hc.continuousOn ho).mono hD)
  have hp' : p ∈ sectionAt (closedBall (0:E) R) u t := fun z hz => hp z (hD hz)
  have hz : (0:E) ∈ sectionAt (closedBall (0:E) R) u t := by
    intro z hz
    rw [inner_zero_left]
    linarith [hn z (hD hz)]
  have hb := dist_le_diam_of_mem hk.isBounded hp' hz
  rw [dist_zero_right] at hb
  exact (pow_le_pow_left₀ (norm_nonneg p) hb _).trans
    ((h t ⟨h0,ht.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le))
end P21481

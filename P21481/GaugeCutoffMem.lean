import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_cutoff_mem (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {y : E} (hy : y ∈ D) {h r : ℝ} (hh : 0 < h)
    (hr : r = (d+1:ℝ) * (gauge (K:Set E) y)^d / h) (hb : r < h⁻¹) :
    y ∈ (K:Set E) := by
  have ht : gauge (K:Set E) y ≤ 1 := by
    by_contra! ht
    have hp := one_le_pow₀ ht.le (n := d)
    rw [hr,← one_div,div_lt_div_iff_of_pos_right hh] at hb
    exact hb.not_ge (one_le_mul_of_one_le_of_one_le (by simp) hp)
  have hl : G y ≤ 1^(d+1) := by
    rw [hg _ hy]
    exact pow_le_pow_left₀ (gauge_nonneg _) ht _
  have hs := he 1 one_pos
  rw [one_smul] at hs
  rw [hs]
  exact subset_closure (show (y,(1:ℝ)^(d+1)) ∈ {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}
    from ⟨hy,hl⟩)

end P21481

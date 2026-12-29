import P21481.RankComparison
open scoped Pointwise

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  {u : E → ℝ} (q : SectionBlowup u d)

theorem fiber_exclusion (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (n : ℕ) {w y : E} (hw : 8*d < ‖w‖)
    (hy : ‖y - (q.a n + (1/2:ℝ) • w)‖ < 1) : y ∉ blowupSection q n 2 := by
  intro h
  obtain ⟨z,hz,he⟩ := mem_smul_set.mp (sectionAt_subset_smul hn (by norm_num : (1:ℝ) ≤ 2)
    (show q.L n y ∈ sectionAt _ _ (2*q.t n) from h))
  let x := (q.L n).symm z
  have hx : ‖x-q.a n‖ ≤ d := by
    rw [← dist_eq_norm]
    apply mem_closedBall.mp
    apply q.outerBall n
    change q.L n ((q.L n).symm z) ∈ sectionAt (closedBall (0:E) q.R) u (q.t n)
    rwa [LinearEquiv.apply_symm_apply]
  have heq : y = (2:ℝ) • x := by
    apply (q.L n).injective
    rw [map_smul,show q.L n x = z from (q.L n).apply_symm_apply z,he]
  have h3 : ‖y - q.a n‖ ≤ 3*d := by
    rw [heq,show (2:ℝ) • x - q.a n = (2:ℝ) • (x-q.a n)+q.a n by
      rw [two_smul,two_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [q.center n]
  have ht := norm_sub_le_norm_sub_add_norm_sub (q.a n+(1/2:ℝ) • w) y (q.a n)
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    norm_sub_rev _ y] at ht
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  linarith
end P21481

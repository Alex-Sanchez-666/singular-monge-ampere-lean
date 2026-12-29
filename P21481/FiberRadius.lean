import P21481.ShortSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

theorem fiber_radius (v : OrthonormalBasis (Fin d) ℝ E) {K : Set E}
    (hc : Convex ℝ K) (hi : closedBall (0:E) 1 ⊆ K)
    {M A : ℝ} (hA : 0 < A) (hb : ∀ w ∈ shortSpace v k, w ∈ K → ‖w‖ ≤ M)
    {x : E} (hx : x ∈ K) (hl : ∀ i : Fin d, i.val < k → |⟪v i,x⟫| ≤ A)
    (hd : 0 < (d:ℝ)) :
    ‖x‖ ≤ (1+d*A)*M + d*A := by
  obtain ⟨z,hz,hs⟩ := long_correction v k (A⁻¹ • x) (by
    intro i h
    rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hA),
      inv_mul_le_iff₀ hA,mul_one]
    exact hl i h)
  let y := A • z
  have hy : ‖y‖ ≤ d*A := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg hA.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hz hA.le
  have hF : x-y ∈ shortSpace v k := by
    have hh := (shortSpace v k).smul_mem A hs
    rwa [smul_sub,smul_inv_smul₀ hA.ne'] at hh
  let t := (d:ℝ)*A
  have ht : 0 < t := mul_pos hd hA
  have hn : t⁻¹ • (-y) ∈ K := by
    apply hi
    rw [mem_closedBall,dist_zero_right,norm_smul,norm_neg,Real.norm_of_nonneg (inv_pos.mpr ht).le,
      inv_mul_le_iff₀ ht,mul_one]
    exact hy
  have hh := hc hx hn (show 0 ≤ (1+t)⁻¹ by positivity)
    (show 0 ≤ (1+t)⁻¹*t by positivity) (by field_simp)
  rw [← smul_smul,smul_inv_smul₀ ht.ne',← smul_add,← sub_eq_add_neg] at hh
  have H := hb _ ((shortSpace v k).smul_mem (1+t)⁻¹ hF) hh
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+t)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < 1+t)] at H
  exact (norm_le_norm_sub_add x y).trans (add_le_add H hy)
end P21481

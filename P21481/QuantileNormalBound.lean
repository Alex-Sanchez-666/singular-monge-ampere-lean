import P21481.ContourMap
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}


omit [FiniteDimensional ℝ E] in
theorem quantile_normal_bound {Q : E → E} {x z : E} {r ε : ℝ}
    (hq : ∀ t ∈ ball (0:E) 1, Q t ∈ slopes (ball 0 1) u t)
    (hx : x ∈ ball (0:E) 1) (hn : ⟪z,Q x - Q 0⟫ ≤ 0)
    (hr : 0 < r) (hr' : r < 1) (he : 0 < ε)
    (hs : ∀ t, ‖t‖ = r → dist (Q t) (Q 0) < ε / 2)
    (hd : dist x z < r / 2) : dist (Q x) (Q 0) < ε := by
  rw [dist_eq_norm] at hd ⊢
  by_cases hy : Q x - Q 0 = 0
  · simpa [hy] using he
  let t := r • polarUnit (Q x - Q 0)
  have ht : ‖t‖ = r := by
    unfold t
    rw [norm_smul,
      polarUnit_norm hy,mul_one,Real.norm_of_nonneg hr.le]
  have ht' := mem_ball_zero_iff.mpr (ht.trans_lt hr')
  have h1 := hq x hx t ht'
  have h2 := hq t ht' 0 (mem_ball_self one_pos)
  have h3 := hq 0 (mem_ball_self one_pos) x hx
  have h4 := real_inner_le_norm (x-z) (Q x - Q 0)
  have h5 := real_inner_le_norm (Q t - Q 0) t
  have h6 : ⟪Q x - Q 0,t⟫ = r * ‖Q x - Q 0‖ := by
    unfold t
    rw [real_inner_smul_right,polarUnit,real_inner_smul_right,real_inner_self_eq_norm_sq,
      sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hy)]
  have hb := hs t ht
  rw [dist_eq_norm] at hb
  rw [ht] at h5
  rw [inner_sub_left,inner_sub_right,real_inner_comm _ x,real_inner_comm _ x] at h4
  rw [inner_sub_left] at h5 h6
  rw [inner_sub_right] at h1
  rw [sub_zero] at h3
  rw [zero_sub,inner_neg_right] at h2
  by_contra! hh
  nlinarith [mul_lt_mul_of_pos_right hb hr,
    mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hy),mul_le_mul_of_nonneg_left hh hr.le]
end P21481

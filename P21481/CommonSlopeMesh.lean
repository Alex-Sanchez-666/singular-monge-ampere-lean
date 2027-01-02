import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem common_slope_mesh {u v : E → ℝ} {x : E}
    (p : E → E) (hu : ∀ y ∈ ball (0:E) 1, p y ∈ slopes (ball 0 1) u y)
    (hv : ∀ y ∈ ball (0:E) 1, p y ∈ slopes (ball 0 1) v y)
    (hx : x ∈ ball (0:E) 1) (n : ℕ) (hn : 0 < n) :
    n * ((u x - u 0) - (v x - v 0)) ≤ ⟪p x,x⟫ - ⟪p 0,x⟫ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let z (i : ℕ) := ((i:ℝ)/n) • x
  have hz (i : ℕ) (hi : i ≤ n) : z i ∈ ball (0:E) 1 := by
    rw [mem_ball,dist_zero_right] at hx ⊢
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one hn').mpr (by exact_mod_cast hi))) hx
  have hs (i : ℕ) (hi : i ≤ n) :
      n * ((u (z i) - u 0) - (v (z i) - v 0)) ≤ ⟪p (z i),x⟫ - ⟪p 0,x⟫ := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hi' : i ≤ n := by omega
      have h1 := hu _ (hz _ hi) _ (hz _ hi')
      have h2 := hv _ (hz _ hi') _ (hz _ hi)
      have hd : z (i+1) - z i = (n:ℝ)⁻¹ • x := by
        unfold z
        rw [← sub_smul,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      rw [← neg_sub,hd,inner_neg_right,real_inner_smul_right] at h1
      rw [hd,real_inner_smul_right] at h2
      have ha := mul_le_mul_of_nonneg_left h1 hn'.le
      have hb := mul_le_mul_of_nonneg_left h2 hn'.le
      field_simp at ha hb
      linarith [ih hi']
  simpa [z,div_self hn'.ne'] using hs n le_rfl
end P21481

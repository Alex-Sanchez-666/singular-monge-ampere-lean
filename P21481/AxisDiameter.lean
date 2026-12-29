import P21481.AxisNorm
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem axis_diameter {d : ℕ} [NeZero d] (L : E ≃ₗ[ℝ] E)
    {v w : OrthonormalBasis (Fin d) ℝ E} {l : Fin d → ℝ}
    (h : ∀ i, L (v i) = l i • w i) (hp : ∀ i, 0 < l i) (hm : Antitone l)
    {K : Set E} (hk : Bornology.IsBounded K) {a : E}
    (hi : closedBall a 1 ⊆ L ⁻¹' K) (ho : L ⁻¹' K ⊆ closedBall a (d:ℝ)) :
    2 * l 0 ≤ diam K ∧ diam K ≤ 2 * d * l 0 := by
  have h0 := hp 0
  constructor
  · have hx : L (a + v 0) ∈ K := hi (by simp [mem_closedBall,dist_eq_norm])
    have hy : L (a - v 0) ∈ K := hi (by simp [mem_closedBall,dist_eq_norm,sub_eq_add_neg])
    have H := dist_le_diam_of_mem hk hx hy
    rw [dist_eq_norm,← map_sub,show a + v 0 - (a - v 0) = (2:ℝ) • v 0 by
      rw [two_smul]; abel,map_smul,h,norm_smul,norm_smul,w.norm_eq_one,
      Real.norm_of_nonneg h0.le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_one] at H
    exact H
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨z,rfl⟩ := L.surjective x
  obtain ⟨u,rfl⟩ := L.surjective y
  have hz := mem_closedBall.mp (ho (show z ∈ L ⁻¹' K from hx))
  have hu := mem_closedBall.mp (ho (show u ∈ L ⁻¹' K from hy))
  have hd : ‖z-u‖ ≤ 2*d := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z u a]
  rw [dist_eq_norm,← map_sub,mul_comm (2*(d:ℝ))]
  exact (axis_norm_le (A:=L.toLinearMap) (v:=v) (w:=w) (l:=l) h h0.le
    (fun i => by rw [abs_of_pos (hp i)]; exact hm (Fin.zero_le i)) (z-u)).trans
      (mul_le_mul_of_nonneg_left hd h0.le)
end P21481

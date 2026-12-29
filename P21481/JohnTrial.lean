import P21481.Sections
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem john_trial_mem {K : Set E} (hk : Convex ℝ K) (hb : closedBall (0:E) 1 ⊆ K)
    {x e z : E} (hx : x ∈ K) (he : ‖e‖ = 1) (hz : ‖z‖ ≤ 1)
    {h : ℝ} (hh : 0 < h) (hl : h < 1/2) :
    (1+h+h^2)⁻¹ • ((z - h • e) + (h*(1+⟪e,z⟫)) • x) ∈ K := by
  let q := ⟪e,z⟫
  let a := 1-h*q+h^2
  let b := h*(1+q)
  let d := 1+h+h^2
  have hq : |q| ≤ 1 := (abs_real_inner_le_norm e z).trans (by rw [he,one_mul]; exact hz)
  have h1 : h*q ≤ h := by nlinarith [(abs_le.mp hq).2]
  have ha : 0 < a := by unfold a; nlinarith
  have hd : 0 < d := by unfold d; positivity
  have h2 : 0 ≤ b := mul_nonneg hh.le (by linarith [(abs_le.mp hq).1])
  have hn : ‖z - h • e‖ ≤ a := by
    apply le_of_sq_le_sq _ ha.le
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm e z,norm_smul,he,
      Real.norm_of_nonneg hh.le,mul_one]
    change ‖z‖ ^ 2 - 2 * (h*q) + h^2 ≤ _
    unfold a
    nlinarith [norm_nonneg z,sq_nonneg (h^2-h*q)]
  have hm : a⁻¹ • (z - h • e) ∈ K := by
    apply hb
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le]
    exact (inv_mul_le_iff₀ ha).mpr (by simpa using hn)
  have H := hk hm hx (show 0 ≤ d⁻¹*a by positivity) (show 0 ≤ d⁻¹*b by positivity)
    (by rw [← mul_add,show a+b=d by unfold a b d; ring, inv_mul_cancel₀ hd.ne'])
  rw [mul_smul,mul_smul,smul_inv_smul₀ ha.ne',← smul_add] at H
  exact H
end P21481

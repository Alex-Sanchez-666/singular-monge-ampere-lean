import P21481.AxisNorm
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

def capSign (j : Bool) : ℝ := if j then 1 else -1

theorem capSign_abs (j : Bool) : |capSign j| = 1 := by cases j <;> simp [capSign]

noncomputable def capForm (v : OrthonormalBasis (Fin d) ℝ E) (e : E)
    (i : Fin d) (j : Bool) : E →ₗ[ℝ] ℝ :=
  (innerSL ℝ e).toLinearMap + (capSign j/2) • (innerSL ℝ (v i)).toLinearMap

theorem capForm_bounds (v : OrthonormalBasis (Fin d) ℝ E) {e : E} (he : ‖e‖ = 1)
    (i : Fin d) (j : Bool) :
    1/2 ≤ capForm v e i j e ∧ ∀ x, |capForm v e i j x| ≤ 2*‖x‖ := by
  have h (x : E) : |capSign j/2 * ⟪v i,x⟫| ≤ 1/2*‖x‖ := by
    rw [abs_mul,abs_div,capSign_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (by rw [v.norm_eq_one,one_mul])) (by norm_num)
  constructor
  · change 1/2 ≤ ⟪e,e⟫ + capSign j/2 * ⟪v i,e⟫
    rw [real_inner_self_eq_norm_sq,he]
    linarith [(abs_le.mp (h e)).1]
  intro x
  change |⟪e,x⟫ + capSign j/2 * ⟪v i,x⟫| ≤ _
  apply (abs_add_le _ _).trans
  linarith [abs_real_inner_le_norm e x,h x,norm_nonneg x,
    show ‖e‖*‖x‖ = ‖x‖ by rw [he,one_mul]]

theorem capForm_cover (v : OrthonormalBasis (Fin d) ℝ E) (e : E)
    {x : E} (hx : 1/2 < ‖x‖) {r : ℝ} (hr : d*(2*r) ≤ 1/2) :
    ∃ i : Fin d, ∃ j l : Bool, r < capSign l * capForm v e i j x := by
  by_contra! h
  have ht (i : Fin d) : |⟪v i,x⟫| ≤ 2*r := by
    have H (j l : Bool) : capSign l * (⟪e,x⟫ + capSign j/2 * ⟪v i,x⟫) ≤ r := h i j l
    simp [capSign] at H
    apply abs_le.mpr
    constructor <;> linarith [H.1.1,H.1.2,H.2.1,H.2.2]
  have hsum := norm_sum_le Finset.univ (fun i : Fin d => ⟪v i,x⟫ • v i)
  rw [v.sum_repr'] at hsum
  apply (not_le.mpr hx)
  apply hsum.trans
  calc
    _ ≤ ∑ _i : Fin d, 2*r := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,v.norm_eq_one,mul_one,Real.norm_eq_abs]
      exact ht i
    _ = (d:ℝ)*(2*r) := by simp
    _ ≤ _ := hr
end P21481

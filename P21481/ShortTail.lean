import P21481.PoleMap
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} [NeZero d]

def shortTail (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (h : ℝ) : Set E :=
  {x | ‖x‖ < 1 ∧ ∃ i : Fin d, k ≤ i.val ∧ h < |⟪v i,x⟫|}

omit [NeZero d] in
theorem tail_open (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (h : ℝ) :
    IsOpen (shortTail v k h) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,i,hi,hix⟩
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx),
    (continuous_const.inner continuous_id).abs.continuousAt.eventually
      (lt_mem_nhds hix)] with y hy hiy
  exact ⟨hy,i,hi,hiy⟩

theorem tail_band (v : OrthonormalBasis (Fin d) ℝ E) {k : ℕ} (hk : 0 < k)
    {h a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {x : E} (hx : x ∈ shortTail v k h)
    {y : E} (he : y = a • x + (1-a) • (⟪v 0,x⟫ • v 0)) :
    y ∈ ball (0:E) 1 ∧ (∀ i : Fin d, k ≤ i.val → |⟪v i,y⟫| ≤ a) ∧
      ∃ i : Fin d, k ≤ i.val ∧ a*h < |⟪v i,y⟫| := by
  obtain ⟨hx,i,hi,hh⟩ := hx
  have ht (j : Fin d) : |⟪v j,x⟫| ≤ ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [v.norm_eq_one,one_mul])
  have H (j : Fin d) (hj : k ≤ j.val) : |⟪v j,y⟫| = a * |⟪v j,x⟫| := by
    have hz : j ≠ 0 := by intro h0; subst j; simp at hj; omega
    rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal,ite_eq_right hz,mul_zero,mul_zero,add_zero,
      abs_mul,abs_of_pos ha]
  refine ⟨?_,?_,i,hi,by rw [H i hi]; exact mul_lt_mul_of_pos_left hh ha⟩
  · rw [mem_ball,dist_zero_right,he]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,norm_smul,norm_smul,v.norm_eq_one,mul_one,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (sub_nonneg.mpr ha'),Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (ht 0) (sub_nonneg.mpr ha')]
  intro j hj
  rw [H j hj]
  exact mul_le_of_le_one_right ha.le ((ht j).trans hx.le)
end P21481

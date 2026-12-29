import P21481.PowerSquareSum
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem lineFirst_sq_le (g : E → ℝ) (w v : E) :
    (lineFirst g w v)^2 ≤ ‖fderiv ℝ g w‖^2 * ‖v‖^2 := by
  rw [← mul_pow,← sq_abs,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ g w).le_opNorm v) _

theorem neg_lineSecond_le (g : E → ℝ) (w v : E) :
    -lineSecond g w v ≤ ‖fderiv ℝ (fderiv ℝ g) w‖ * ‖v‖^2 := by
  let L := fderiv ℝ (fderiv ℝ g) w
  calc
    _ ≤ |lineSecond g w v| := neg_le_abs _
    _ = ‖L v v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L v‖ * ‖v‖ := (L v).le_opNorm v
    _ ≤ ‖L‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg _)
    _ = _ := by rw [mul_assoc, sq]

theorem compact_line_estimates {K : Set E} {R : E → ℝ} {c : ℝ}
    (ho : IsOpen W) (hk : ContDiffOn ℝ ∞ f W) (hr : ContDiffOn ℝ ∞ R W)
    (hK : IsCompact K) (hi : K ⊆ W) (hc : 0 < c)
    (hb : ∀ w ∈ K, ∀ v, c*‖v‖^2 ≤ lineSecond f w v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K, ∀ v, SquareEstimates γ M
      (f w) (lineFirst f w v) (lineSecond f w v) (R w) (lineFirst R w v) (lineSecond R w v) := by
  have hf := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hk).2
  have h1 := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hr).2
  have h2 := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp h1).2
  obtain ⟨B,hB⟩ := hK.bddAbove_image ((((hf.continuousOn.norm.pow 2).add
    (h1.continuousOn.norm.pow 2)).add h2.continuousOn.norm).mono hi)
  refine ⟨max B 0 / c, by positivity, ?_⟩
  intro w hw v
  have h : ‖fderiv ℝ f w‖^2 + ‖fderiv ℝ R w‖^2 + ‖fderiv ℝ (fderiv ℝ R) w‖ ≤ B :=
    hB (mem_image_of_mem _ hw)
  have aux (t : ℝ) (ht : t ≤ B) : t * ‖v‖^2 ≤ max B 0 / c * lineSecond f w v := by
    calc
      _ ≤ max B 0 * ‖v‖^2 := mul_le_mul_of_nonneg_right (ht.trans (le_max_left _ _)) (sq_nonneg _)
      _ = max B 0 / c * (c * ‖v‖^2) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb w hw v) (by positivity)
  have h3 := norm_nonneg (fderiv ℝ (fderiv ℝ R) w)
  exact Or.inl ⟨le_trans (by positivity) (hb w hw v),
    (lineFirst_sq_le f w v).trans (aux _ (by nlinarith)),
    (lineFirst_sq_le R w v).trans (aux _ (by nlinarith)),
    (neg_lineSecond_le R w v).trans (aux _ (by nlinarith))⟩
end P21481

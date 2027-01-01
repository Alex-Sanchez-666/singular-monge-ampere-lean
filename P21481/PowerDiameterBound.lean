import P21481.CylinderSubsequence
import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

theorem power_diameter_bdd {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ z, 0 ≤ f z) (hz : f 0 = 0) {k : ℕ} (hk : 0 < k)
    {C : ℝ}
    (h : ∀ᶠ s in atTop, diam (sectionAt univ f s)^(k+1) ≤ C*s)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht' : Tendsto t atTop atTop) (x : E) :
    BddAbove (range fun i => f ((t i)^((k:ℝ)/(k+1)) • x) / t i) := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  obtain ⟨B,hB⟩ := (tendsto_inv_atTop_zero.comp ht').bddAbove_range
  refine ⟨max (s*B) ((C*‖x‖^(k+1))^(1/(k:ℝ))),?_⟩
  rintro _ ⟨i,rfl⟩
  let z := (t i)^((k:ℝ)/(k+1)) • x
  obtain ⟨y,hy⟩ := slopes_nonempty isOpen_univ hc (mem_univ z)
  let r := ‖z‖*‖y‖
  have hf : f z ≤ r := by
    have ha := hy 0 (mem_univ _)
    rw [zero_sub,inner_neg_right,hz] at ha
    unfold r
    linarith [real_inner_le_norm y z]
  apply (div_le_div_of_nonneg_right hf (ht i).le).trans
  rcases le_total r s with hr|hr
  · apply le_max_of_le_left
    rw [div_eq_mul_inv]
    exact mul_le_mul hr (hB (mem_range_self i)) (inv_nonneg.mpr (ht i).le) (hs s le_rfl).2.le
  apply le_max_of_le_right
  obtain ⟨hd,hpos⟩ := hs r hr
  have hcomp := sectionAt_isCompact one_pos hpos.le (subset_univ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  have h0 : (0:E) ∈ sectionAt univ f r := by
    intro w _
    rw [inner_zero_left]
    linarith [hn w]
  have hy' : ‖y‖ ≤ diam (sectionAt univ f r) := by
    rw [← dist_zero_right]
    exact dist_le_diam_of_mem hcomp.isBounded (slope_mem_section hy (hn z)) h0
  have hp := (pow_le_pow_left₀ (norm_nonneg y) hy' (k+1)).trans hd
  have hi := ht i
  have he : ‖z‖^(k+1) = (t i)^k*‖x‖^(k+1) := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hi.le _),mul_pow,
      ← Real.rpow_mul_natCast hi.le,Nat.cast_add,Nat.cast_one,
      div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  apply root_bound hk (div_nonneg hpos.le hi.le)
  rw [div_pow,div_le_iff₀ (pow_pos hi k)]
  apply le_of_mul_le_mul_right _ hpos
  rw [← pow_succ]
  calc
    r^(k+1) = ‖z‖^(k+1)*‖y‖^(k+1) := mul_pow _ _ _
    _ ≤ ‖z‖^(k+1)*(C*r) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [he]; ring

end P21481

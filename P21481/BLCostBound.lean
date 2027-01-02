import P21481.BLCost
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped NNReal
variable {R t m : ℝ} {F g : E → ℝ} {K : ℝ≥0}

theorem bl_gap_bound (hg : LipschitzWith K g) (ht : 0 < t) {x v : E}
    (hm : m * ‖v‖^2 ≤ F (x+v) + F (x-v) - 2*F x) :
    blGap F g t x v ≤ t * (2*K) * ‖v‖ - m * ‖v‖^2 := by
  have h := hg.dist_le_mul (x+v) (x-v)
  rw [Real.dist_eq,dist_eq_norm,show x+v-(x-v) = (2:ℝ) • v by module,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  unfold blGap
  linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) ht.le]

theorem bl_maximizer_bound (hg : LipschitzWith K g) (ht : 0 < t) {x v : E}
    (hm : 0 < m) (hF : m * ‖v‖^2 ≤ F (x+v) + F (x-v) - 2*F x)
    (hv : 0 ≤ blGap F g t x v) : ‖v‖ ≤ t * (2*K/m) := by
  by_cases h : v = 0
  · rw [h,norm_zero]; positivity
  rw [← mul_div_assoc,le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  linarith [bl_gap_bound hg ht hF]

variable [FiniteDimensional ℝ E]
theorem bl_cost_bound (hF : Continuous F) (hg : LipschitzWith K g) (hR : 0 < R)
    (hm : 0 < m) (ht : 0 < t) {x : E}
    (h : ∀ v : E, ‖v‖ ≤ R → m * ‖v‖^2 ≤ F (x+v) + F (x-v) - 2*F x) :
    0 ≤ blCost F g R t x ∧ blCost F g R t x ≤ 2*K*(2*K/m) := by
  obtain ⟨v,hv,he,h0,_⟩ := bl_cost_max hF hg.continuous hR t x
  have hb := bl_maximizer_bound hg ht hm (h v hv) h0
  rw [he]
  refine ⟨div_nonneg h0 (sq_nonneg _),(div_le_iff₀ (by positivity : 0 < t^2)).mpr ?_⟩
  have hl := (bl_gap_bound hg ht (h v hv)).trans (sub_le_self _ (mul_nonneg hm.le (sq_nonneg _)))
  apply hl.trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ t*(2*(K:ℝ)))).trans
  exact le_of_eq (by ring)

end P21481

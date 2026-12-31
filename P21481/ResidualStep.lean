import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem residual_step {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (v e : E) {s : ℝ} (hs : 0 < s) (hv : ‖v‖ ≤ s) :
    ∃ w : E, ‖w‖ ≤ t * s ∧ ‖v+w‖ ≤ 2 * s ∧ ⟪e,w⟫ = t * s * ‖e‖ := by
  let w := (t * s) • polarUnit e
  have hw : ‖w‖ ≤ t * s := by
    by_cases he : e = 0
    · simp [w,he,polarUnit]; positivity
    unfold w
    rw [norm_smul,polarUnit_norm he, mul_one,Real.norm_of_nonneg (by positivity)]
  refine ⟨w,hw,(norm_add_le _ _).trans ?_,?_⟩
  · nlinarith
  · have he : ⟪e,polarUnit e⟫ = ‖e‖ := by
      by_cases h : e = 0
      · simp [h]
      rw [polarUnit,real_inner_smul_right,real_inner_self_eq_norm_sq,
        sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]
    unfold w
    rw [real_inner_smul_right,he]

end P21481

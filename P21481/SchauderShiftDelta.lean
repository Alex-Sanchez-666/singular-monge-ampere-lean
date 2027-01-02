import P21481.SchauderQuadDelta
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schShift_delta {B C : E →L[ℝ] E} {a c δ r T : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ δ) (ht : 0 ≤ T)
    (hlip : ∀ u v : ℝ, |schCut u-schCut v| ≤ T * |u-v|)
    (hb : ∀ v, ‖B v‖ ≤ ‖v‖ / a)
    (he : ∀ v, ‖B v - C v‖ ≤ δ * ‖v‖)
    (hB : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v)
    (hC : ∀ v, ‖v‖ ^ 2 ≤ schQuad c C v)
    {z p : E} (hr : 0 < r) (hz : ‖z-p‖ ≤ r/2) (v : E) :
    let d := |schProfile c B (r⁻¹ • (p + r • v - z)) -
      schProfile c C (r⁻¹ • (p + r • v - p))|
    (‖v‖ ≤ 2 → d ≤ T * (c * (6/a * (‖z-p‖/r) + 9*δ))) ∧
      (2 < ‖v‖ → d = 0) := by
  let u := r⁻¹ • (p + r • v - z)
  have hu : ‖u-v‖ = ‖z-p‖/r := by
    have e : u-v = r⁻¹ • (p-z) := by
      unfold u
      rw [show p+r • v-z = p-z+r • v by abel,smul_add,inv_smul_smul₀ hr.ne',
        add_sub_cancel_right]
    rw [e,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,norm_sub_rev,
      div_eq_inv_mul]
  have hs : ‖u-v‖ ≤ 1/2 := by rw [hu,div_le_iff₀ hr]; linarith
  simp only [add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  constructor
  · intro hv
    have hw : ‖u‖ ≤ 3 := by linarith [norm_sub_norm_le u v]
    exact (hlip _ _).trans (mul_le_mul_of_nonneg_left
      ((schQuad_delta ha hc hd hb he hw (show ‖v‖ ≤ 3 by linarith)).trans_eq
        (by rw [hu])) ht)
  · intro hv
    have hw : 1 ≤ ‖u‖ := by
      have h := norm_sub_norm_le v u
      rw [norm_sub_rev v u] at h
      linarith
    rw [schProfile_zero hB hw,schProfile_zero hC (by linarith : 1 ≤ ‖v‖),sub_zero,abs_zero]

end P21481

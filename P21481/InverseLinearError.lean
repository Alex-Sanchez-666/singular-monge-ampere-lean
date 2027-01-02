import P21481.MintyGraph
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A derivative within a possibly non-open set suffices for a uniform
inverse estimate. No local inverse theorem is needed. -/
theorem inverse_linear_error {S : Set E} {T : E → E} {y : E} {L : E ≃L[ℝ] E}
    (hd : HasFDerivWithinAt T (L : E →L[ℝ] E) S y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[S] y, ‖z-y-L.symm (T z-T y)‖ ≤ ε * ‖T z-T y‖ := by
  let B := (L.symm : E →L[ℝ] E)
  let C := ‖B‖+1
  have hC : 0 < C := by unfold C; positivity
  let δ := min (1/(2*C)) (ε/(2*C^2))
  have hδ : 0 < δ := by unfold δ; positivity
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (show δ ≤ 1/(2*C) from min_le_left _ _)
  have h2 := (le_div_iff₀ (by positivity : 0 < 2*C^2)).mp (show δ ≤ ε/(2*C^2) from min_le_right _ _)
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hd
  filter_upwards [hd hδ] with z hz
  let v := T z-T y
  let w := z-y
  have he : ‖w-B v‖ ≤ C * (δ * ‖w‖) := by
    have h := B.le_opNorm (v - L w)
    rw [map_sub,show B (L w) = w from L.symm_apply_apply w,norm_sub_rev] at h
    exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz (norm_nonneg _) hC.le)
  have hb : ‖w‖ ≤ 2*C*‖v‖ := by
    have ht : ‖w‖ ≤ ‖w-B v‖ + ‖B v‖ := by simpa using norm_add_le (w-B v) (B v)
    have hv : ‖B v‖ ≤ C*‖v‖ := (B.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v))
    linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg w)]
  refine he.trans ?_
  calc
    _ ≤ C * (δ * (2*C*‖v‖)) := by gcongr
    _ = δ * (2*C^2) * ‖v‖ := by ring
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
end P21481

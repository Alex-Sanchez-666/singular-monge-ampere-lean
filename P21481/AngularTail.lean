import P21481.RadialTail
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}
omit [FiniteDimensional ℝ E] in
theorem angular_tail_identity {a l : ℕ} (ha : 0 < a) (hl : 2 ≤ l)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hw : w ∈ W) (hk : ContinuousOn k W)
    {s Q : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hQ : 0 < Q) (hQ' : Q < 1)
    (he : ∀ r ∈ Icc s 1, k (r • w) = (1-r^2*Q)^(-(l:ℝ)⁻¹)) :
    angularIntegral a k w = s^a * angularIntegral a k (s • w) +
      Q^(-((a:ℝ)/2)) * edgeTail l ((a:ℝ)/2) ((1-s^2*Q)^((l:ℝ)⁻¹)) -
      Q^(-((a:ℝ)/2)) * edgeTail l ((a:ℝ)/2) ((1-Q)^((l:ℝ)⁻¹)) := by
  let g := fun r : ℝ => r^(a-1)*k (r • w)
  let F := fun r : ℝ => -(Q^(-((a:ℝ)/2))) *
    edgeTail l ((a:ℝ)/2) ((1-r^2*Q)^((l:ℝ)⁻¹))
  have hd : ∀ r ∈ uIcc s 1, HasDerivAt F (g r) r := by
    rw [uIcc_of_le hs']
    intro r hr
    have hr0 := hs.trans_le hr.1
    have hr1 : r^2*Q < 1 :=
      (mul_le_of_le_one_left hQ.le (pow_le_one₀ hr0.le hr.2)).trans_lt hQ'
    unfold g
    rw [he r hr]
    exact radialTail_deriv ha hl hr0 hQ hr1
  have hi : IntervalIntegrable g volume 0 1 := weighted_integrable (a-1) hc h0 hw hk
  have h1 : IntervalIntegrable g volume 0 s := hi.mono_set (by
    rw [uIcc_of_le hs.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hs')
  have h2 : IntervalIntegrable g volume s 1 := h1.symm.trans hi
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd h2
  simp only [F,one_pow,one_mul] at hh
  rw [angularIntegral_rescale ha k w s]
  change (∫ r in (0:ℝ)..1, g r) = (∫ r in (0:ℝ)..s, g r) + _ - _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,hh]
  ring
end P21481

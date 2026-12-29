import P21481.EdgePrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set MeasureTheory
namespace P21481

theorem radial_lt_one {Q r : ℝ} (hQ : Q < 1) (hr : r ∈ uIcc (0:ℝ) 1) :
    r^2*Q < 1 := by
  rw [uIcc_of_le zero_le_one] at hr
  rcases le_or_gt Q 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans_lt zero_lt_one
  exact (mul_le_of_le_one_left h.le (pow_le_one₀ hr.1 hr.2)).trans_lt hQ

theorem edgeWeight_continuous (n : ℕ) (b : ℝ) {Q : ℝ} (hQ : Q < 1) :
    ContinuousOn (edgeWeight n b Q) (uIcc (0:ℝ) 1) := by
  intro r hr
  have hh : ContinuousAt (fun x : ℝ => 1-x^2*Q) r := by fun_prop
  exact ((continuousAt_id.pow n).mul (hh.rpow_const
    (.inl (sub_pos.mpr (radial_lt_one hQ hr)).ne'))).continuousWithinAt

noncomputable def edgeMass (n : ℕ) (b Q : ℝ) := ∫ r in (0:ℝ)..1, edgeWeight n b Q r

theorem edgeMass_bounds (n : ℕ) {b Q : ℝ} (hb : 0 < b) (hq : 0 ≤ Q) (hQ : Q < 1) :
    min 1 b * edgeMass n b Q ≤ (1-Q)^(-b) ∧
    (1-Q)^(-b) ≤ ((n:ℝ)+1+2*b)*edgeMass n b Q := by
  have hc := edgeWeight_continuous n b hQ
  have hi : IntervalIntegrable (edgeWeight n b Q) volume 0 1 := hc.intervalIntegrable
  have hs : IntervalIntegrable (edgeSlope n b Q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact (show Continuous (fun r : ℝ => ((n:ℝ)+1)*(1-r^2*Q)+2*b*(r^2*Q))
      by fun_prop).continuousOn.mul hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => edgePrimitive_deriv n b (radial_lt_one hQ hr)) hs
  simp only [edgePrimitive,one_pow,one_mul,zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero] at he
  have hp (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
    edgeWeight_bounds n hb hq hr.1 (radial_lt_one hQ (by rwa [uIcc_of_le zero_le_one]))
  unfold edgeMass
  rw [← he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on zero_le_one (hi.const_mul _) hs (fun r h => (hp r h).1),
    intervalIntegral.integral_mono_on zero_le_one hs (hi.const_mul _) (fun r h => (hp r h).2)⟩
end P21481

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set
namespace P21481

noncomputable def edgeWeight (n : ℕ) (b Q r : ℝ) := r^n*(1-r^2*Q)^(-b-1)
noncomputable def edgePrimitive (n : ℕ) (b Q r : ℝ) := r^(n+1)*(1-r^2*Q)^(-b)
noncomputable def edgeSlope (n : ℕ) (b Q r : ℝ) :=
  (((n:ℝ)+1)*(1-r^2*Q)+2*b*(r^2*Q))*edgeWeight n b Q r

theorem edgePrimitive_deriv (n : ℕ) (b : ℝ) {Q r : ℝ} (h : r^2*Q < 1) :
    HasDerivAt (edgePrimitive n b Q) (edgeSlope n b Q r) r := by
  have hd : HasDerivAt (fun s : ℝ => 1-s^2*Q) (-(2*r*Q)) r := by
    simpa using ((((hasDerivAt_id' r).pow 2).mul_const Q).const_sub 1)
  have hp := hd.rpow_const (p:=-b) (.inl (sub_pos.mpr h).ne')
  have he : (1-r^2*Q)^(-b) = (1-r^2*Q)^(-b-1)*(1-r^2*Q) := by
    rw [← Real.rpow_add_one (sub_pos.mpr h).ne',sub_add_cancel]
  apply (((hasDerivAt_id' r).pow (n+1)).mul hp).congr_deriv
  simp only [edgeSlope,edgeWeight,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,he,Pi.pow_apply,pow_succ r n]
  ring

theorem edgeWeight_bounds (n : ℕ) {b Q r : ℝ} (hb : 0 < b) (hQ : 0 ≤ Q)
    (hr : 0 ≤ r) (h : r^2*Q < 1) :
    min 1 b * edgeWeight n b Q r ≤ edgeSlope n b Q r ∧
    edgeSlope n b Q r ≤ ((n:ℝ)+1+2*b)*edgeWeight n b Q r := by
  have ht := mul_nonneg (sq_nonneg r) hQ
  have hu := sub_pos.mpr h
  have hw : 0 ≤ edgeWeight n b Q r := by unfold edgeWeight; positivity
  unfold edgeSlope
  constructor
  · apply mul_le_mul_of_nonneg_right _ hw
    linarith only [mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) b) hu.le,
      mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) b) ht,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu.le,mul_nonneg hb.le ht]
  · apply mul_le_mul_of_nonneg_right _ hw
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) ht,mul_nonneg hb.le hu.le]
end P21481

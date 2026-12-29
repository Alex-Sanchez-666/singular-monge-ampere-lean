import P21481.AngularForm
open Set MeasureTheory
namespace P21481

theorem edgeMass_nonneg (n : ℕ) (b : ℝ) {Q : ℝ} (hQ : Q < 1) :
    0 ≤ edgeMass n b Q := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r hr
  have h1 := sub_pos.mpr (radial_lt_one hQ (r:=r) (by rwa [uIcc_of_le zero_le_one]))
  have h2 := hr.1
  unfold edgeWeight
  positivity

theorem angularForm_comparison (n : ℕ) {b Q N : ℝ} (p : ℝ)
    (hb : 0 < b) (hq : 0 ≤ Q) (hQ : Q < 1) (hN : 0 ≤ N) :
    let I := ∫ r in (0:ℝ)..1, r^n*angularForm (b+1) (r^2*Q) (r*p) N
    min 1 b * I ≤ angularForm b Q p N ∧
    angularForm b Q p N ≤ ((n:ℝ)+5+2*b)*I := by
  dsimp only
  rw [angularForm_integral n b hQ,angularForm]
  obtain ⟨h1,h2⟩ := edgeMass_bounds n hb hq hQ
  obtain ⟨h3,h4⟩ := edgeMass_bounds (n+2) (by positivity : 0 < b+1) hq hQ
  rw [show -(b+1) = -b-1 by ring] at h3 h4
  have h5 := edgeMass_nonneg n b hQ
  have h6 := edgeMass_nonneg (n+2) (b+1) hQ
  have h7 : min 1 b * edgeMass (n+2) (b+1) Q ≤ (1-Q)^(-b-1) :=
    (mul_le_mul_of_nonneg_right (min_le_min le_rfl (by linarith : b ≤ b+1)) h6).trans h3
  have h8 := h2.trans (mul_le_mul_of_nonneg_right (by linarith :
    (n:ℝ)+1+2*b ≤ (n:ℝ)+5+2*b) h5)
  push_cast at h4
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h1 hN,mul_le_mul_of_nonneg_right h7 (sq_nonneg p)]
  · linarith only [mul_le_mul_of_nonneg_right h8 hN,mul_le_mul_of_nonneg_right h4 (sq_nonneg p)]
end P21481

import P21481.EdgeMass
open Set MeasureTheory
namespace P21481

/-- The two weights distinguish the ordinary and normal directions. -/
noncomputable def angularForm (b Q p N : ℝ) :=
  (1-Q)^(-b)*N + (1-Q)^(-b-1)*p^2

theorem angularForm_factor {b Q p N : ℝ} (hq : Q < 1) :
    angularForm b Q p N = (1-Q)^(-b)*(N+(1-Q)⁻¹*p^2) := by
  rw [angularForm,Real.rpow_sub_one (sub_pos.mpr hq).ne',div_eq_mul_inv]
  ring

theorem angularForm_nonneg (b : ℝ) {Q : ℝ} (p : ℝ) {N : ℝ} (hq : Q < 1) (hN : 0 ≤ N) :
    0 ≤ angularForm b Q p N := by
  have := sub_pos.mpr hq
  unfold angularForm
  positivity

theorem angularForm_radial (n : ℕ) (b Q p N r : ℝ) :
    r^n*angularForm (b+1) (r^2*Q) (r*p) N =
      edgeWeight n b Q r*N + edgeWeight (n+2) (b+1) Q r*p^2 := by
  simp only [angularForm,edgeWeight,show -(b+1) = -b-1 by ring,pow_add r n 2]
  ring

theorem angularForm_integrable (n : ℕ) (b : ℝ) {Q : ℝ} (hq : Q < 1) (p N : ℝ) :
    IntervalIntegrable (fun r : ℝ => r^n*angularForm (b+1) (r^2*Q) (r*p) N) volume 0 1 := by
  simp_rw [angularForm_radial]
  exact (((edgeWeight_continuous n b hq).mul continuousOn_const).add
    ((edgeWeight_continuous (n+2) (b+1) hq).mul continuousOn_const)).intervalIntegrable

theorem angularForm_integral (n : ℕ) (b : ℝ) {Q : ℝ} (hq : Q < 1) (p N : ℝ) :
    (∫ r in (0:ℝ)..1, r^n*angularForm (b+1) (r^2*Q) (r*p) N) =
      edgeMass n b Q*N + edgeMass (n+2) (b+1) Q*p^2 := by
  simp_rw [angularForm_radial]
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
    rfl
  · exact ((edgeWeight_continuous n b hq).mul continuousOn_const).intervalIntegrable
  · exact ((edgeWeight_continuous (n+2) (b+1) hq).mul continuousOn_const).intervalIntegrable
end P21481

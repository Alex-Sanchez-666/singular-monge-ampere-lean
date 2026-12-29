import P21481.RayPotential
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem ray_pow_log {f : E → ℝ} {L : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f L y) (hy : f y ≠ 0) (m : ℕ) :
    HasFDerivAt (fun z => f z ^ m) (((f y)^m * (m:ℝ) / f y) • L) y := by
  apply (hf.pow m).congr_fderiv
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one,nsmul_eq_mul,pow_succ]
    field_simp

theorem rayMono_deriv (hb : 0 < ⟪e,y⟫) (m n : ℕ) :
    HasFDerivAt (rayMono e m n) (rayMono e m n y • rayLog e m n y) y := by
  have hy := ray_ne_zero hb
  have hA := ray_pow_log (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    (by positivity : ‖y‖^2 ≠ 0) m
  have hi := (hasDerivAt_inv hb.ne').comp_hasFDerivAt y (innerSL ℝ e).hasFDerivAt
  have hB := ray_pow_log hi (inv_ne_zero hb.ne') n
  apply (hA.mul hB).congr_fderiv
  ext1 w
  simp [rayMono,rayLog,two_smul]
  field_simp
  ring
end P21481

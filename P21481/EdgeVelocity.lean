import P21481.EdgeCurvature
namespace P21481

theorem edge_velocity {β u p q ε : ℝ} (hu : 0 < u) (hq : q ≤ 0)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hs : u^β ≤ ε) :
    u^2*(p*β*u^(β-1))^2 ≤ ε^2*(p^2-u*q) ∧
    u^2*|q*β*u^(β-1)+p*β*(p*(β-1)*u^(β-1-1))| ≤ ε*(p^2-u*q) := by
  have ht := Real.rpow_pos_of_pos hu β
  have he : u*u^(β-1) = u^β := by
    rw [mul_comm,← Real.rpow_add_one hu.ne',sub_add_cancel]
  have hf : u^2*u^(β-1-1) = u^β := by
    rw [sq,mul_assoc,mul_comm u (u^(β-1-1)),← Real.rpow_add_one hu.ne',sub_add_cancel,he]
  have h1 := (mul_le_of_le_one_left ht.le hb').trans hs
  have h2 := mul_nonpos_of_nonneg_of_nonpos hu.le hq
  constructor
  · calc
      _ = (β*u^β)^2*p^2 := by rw [← he]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (by linarith)
        (sq_nonneg _) (sq_nonneg _)
  · have h3 : 0 ≤ (1-β)*p^2-u*q := sub_nonneg.mpr
      (h2.trans (mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg _)))
    rw [← abs_of_nonneg (sq_nonneg u),← abs_mul]
    have heq : u^2*(q*β*u^(β-1)+p*β*(p*(β-1)*u^(β-1-1))) =
        -(β*u^β*((1-β)*p^2-u*q)) := by
      linarith only [congrArg (fun z => q*β*u*z) he,
        congrArg (fun z => p^2*β*(β-1)*z) hf]
    rw [heq,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) h3)]
    exact mul_le_mul h1 (by linarith [mul_nonneg hb (sq_nonneg p)]) h3 (ht.le.trans hs)
end P21481

import P21481.CompactJet
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem amplitude_norm_bound {u M X ε : ℝ} (hM : 0 < M)
    (he : 0 < ε) (he' : ε ≤ 1) (hx : 0 ≤ X)
    (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hl : ‖L‖ ≤ M) (hb : ‖B‖ ≤ M) (y z : E)
    (hy : u^2*‖y‖^2 ≤ ε^2*X) (hz : u^2*‖z‖ ≤ ε*X) :
    (u*L y)^2 ≤ (M*ε)^2*X ∧
    u^2*(B y y + L z) ≤ 2*M*ε*X := by
  have hl' (v : E) : ‖L v‖ ≤ M*‖v‖ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  constructor
  · rw [mul_pow,← sq_abs (L y),← Real.norm_eq_abs]
    calc
      _ ≤ u^2*(M*‖y‖)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hl' y) _) (sq_nonneg _)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg M)]
  · have h1 : B y y ≤ M*‖y‖^2 := by
      rw [sq,← mul_assoc]
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact ((B y).le_opNorm y).trans (mul_le_mul_of_nonneg_right
          ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)))
    have h2 : L z ≤ M*‖z‖ := (le_abs_self _).trans (by simpa using hl' z)
    have h3 := hy.trans (mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith) hx)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg u),
      mul_le_mul_of_nonneg_left (add_le_add h3 hz) hM.le]
end P21481

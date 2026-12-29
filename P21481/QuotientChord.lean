import P21481.QuotientTangent
namespace P21481
theorem quotient_support {m n : ℕ} (hm : n < m) {A B R T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hT : 0 < T) :
    A^m/B^n * (1+(m:ℝ)*(R/A-1)-(n:ℝ)*(T/B-1)) ≤ R^m/T^n := by
  have h := quotient_tangent hm (div_pos hR hA) (div_pos hT hB)
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A^m/B^n)).trans
  rw [div_pow,div_pow]
  field_simp
  exact le_rfl

theorem strict_quotient_chord {m n : ℕ} (hm : n < m) {A B R T P Q s t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hT : 0 < T)
    (hP : 0 < P) (hQ : 0 < Q) (hs : 0 < s) (ht : 0 < t) (hst : s+t = 1)
    (h1 : A < s*R+t*P) (h2 : s*T+t*Q ≤ B) :
    A^m/B^n < s*(R^m/T^n)+t*(P^m/Q^n) := by
  have h3 : 0 < s*(R/A-1)+t*(P/A-1) := by
    field_simp
    linarith only [h1,congrArg (fun r => r*A) hst]
  have h4 : s*(T/B-1)+t*(Q/B-1) ≤ 0 := by
    field_simp
    linarith only [h2,congrArg (fun r => r*B) hst]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h5 := mul_pos hm' h3
  have h6 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h4
  refine lt_of_lt_of_le ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (quotient_support hm hA hB hR hT) hs.le)
    (mul_le_mul_of_nonneg_left (quotient_support hm hA hB hP hQ) ht.le))
  rw [mul_left_comm s,mul_left_comm t,← mul_add]
  exact lt_mul_of_one_lt_right (by positivity) (by linarith only [h5,h6,hst])
end P21481

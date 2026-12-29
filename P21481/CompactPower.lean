import P21481.PowerSum
namespace P21481

/-- Compact-region estimate for S = A² + τ² R, A = α + τ k.
Here p,q and r,s are the first two derivatives of k and R. -/
theorem compact_square_bound {A p q R r s γ M τ : ℝ}
    (hg' : γ ≤ 1) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (hq : 0 ≤ q) (hp : p^2 ≤ M*q) (hr : r^2 ≤ M*q) (hs : -s ≤ M*q)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hsmall : 20*τ*M ≤ 1) :
    (1+γ/2)*(2*A*(τ*p)+τ^2*r)^2 ≤
      (A^2+τ^2*R)*(2*((τ*p)^2+A*(τ*q))+τ^2*s) := by
  have hA' : 1 ≤ A^2 := by nlinarith
  have h1 : (2*A*(τ*p))^2 ≤ 4*(A^2*τ^2*(M*q)) := by
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ A^2*τ^2 by positivity)]
  have h2 : (τ^2*r)^2 ≤ A^2*τ^2*(M*q) := by
    have hm : τ^2 ≤ A^2 := by nlinarith
    calc
      _ = τ^2*τ^2*r^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hm (sq_nonneg τ)) hr
        (sq_nonneg _) (by positivity)
  have h3 : (2*A*(τ*p)+τ^2*r)^2 ≤ 10*(A^2*τ^2*(M*q)) := by
    linarith only [h1,h2,sq_nonneg (2*A*(τ*p)-τ^2*r)]
  have h4 : τ*M ≤ 1 := by linarith only [hsmall]
  have h5 : τ*q ≤ 2*((τ*p)^2+A*(τ*q))+τ^2*s := by
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg τ),
      mul_le_mul_of_nonneg_right h4 (mul_nonneg ht.le hq),
      mul_le_mul_of_nonneg_right hA (mul_nonneg ht.le hq),sq_nonneg (τ*p)]
  calc
    _ ≤ 2*(10*(A^2*τ^2*(M*q))) :=
      mul_le_mul (by linarith) h3 (sq_nonneg _) (by norm_num)
    _ = (20*τ*M)*(A^2*(τ*q)) := by ring
    _ ≤ A^2*(τ*q) := mul_le_of_le_one_left (by positivity) hsmall
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity)) h5
      (by positivity) (by positivity)
end P21481

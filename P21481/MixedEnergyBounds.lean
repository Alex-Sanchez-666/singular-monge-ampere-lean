import P21481.RadialScalarBounds
namespace P21481

theorem mixed_energy_bounds {J Q p u H r R N τ f M : ℝ}
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hr : 0 < r) (hN : 0 < N)
    (hf : 1 ≤ f) (hM : f ≤ M)
    (hq : r*J ≤ Q) (hq' : Q ≤ R*J) (hp : p^2 ≤ R*J) (hu : u^2 ≤ N*H)
    (ht : 0 < τ) (hs : 4*τ*N*R ≤ r) :
    let Z := f*Q+2*p*(τ*u)+τ*H
    min (r/2) (τ/2)*(J+H) ≤ Z ∧ Z ≤ max (M*R+r/2) (2*τ)*(J+H) := by
  intro Z
  have hm : 0 < M := lt_of_lt_of_le (by linarith) hM
  have hq0 := (mul_nonneg hr.le hJ).trans hq
  have hl := hq.trans (le_mul_of_one_le_left hq0 hf)
  have hh := mul_le_mul hM hq' hq0 hm.le
  have hh' : 4*τ*N*p^2 ≤ r*J := by
    calc
      _ ≤ 4*τ*N*(R*J) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 4*τ*N*R*J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hJ
  have ha : -(4*N*p^2+H) ≤ 4*p*u := by
    apply (mul_le_mul_iff_right₀ hN).mp
    linarith [sq_nonneg (2*N*p+u)]
  have hb : 4*p*u ≤ 4*N*p^2+H := by
    apply (mul_le_mul_iff_right₀ hN).mp
    linarith [sq_nonneg (2*N*p-u)]
  constructor
  · rw [mul_add]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hJ)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hH))
    unfold Z
    linarith [mul_le_mul_of_nonneg_left ha ht.le]
  rw [mul_add (max _ _)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hH))
  unfold Z
  linarith [mul_le_mul_of_nonneg_left hb ht.le,mul_nonneg ht.le hH]
end P21481

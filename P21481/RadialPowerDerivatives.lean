import P21481.ModelRadial
open Set
namespace P21481

theorem radial_power_derivatives (K : ℝ) {p : ℝ} (hp : 0 < p) :
    (∀ t > (0:ℝ), HasDerivAt (fun r : ℝ => K*r^(1+p)/(1+p)) (K*t^p) t) ∧
    (∀ t > (0:ℝ), HasDerivAt (fun r : ℝ => K*r^p) (p*(K*t^(p-1))) t) := by
  constructor
  · intro t ht
    have h := (((hasDerivAt_id' t).rpow_const (p := 1+p) (.inl ht.ne')).const_mul K).div_const (1+p)
    convert h using 1
    rw [show 1+p-1 = p by ring]
    field_simp
  · intro t ht
    convert ((hasDerivAt_id' t).rpow_const (p := p) (.inl ht.ne')).const_mul K using 1
    ring

theorem annular_power_bounds {K p : ℝ} (hk : 0 < K) (hp : 0 < p) (hp' : p ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 2) :
    let a := p*(K*(2:ℝ)^(p-1))/2
    let b := K*(1/2:ℝ)^(p-1)/2
    2*a ≤ p*(K*t^(p-1)) ∧ p*(K*t^(p-1)) ≤ K*t^(p-1) ∧ K*t^(p-1) ≤ 2*b := by
  intro a b
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hl := Real.rpow_le_rpow_of_nonpos ht' ht.2 (sub_nonpos.mpr hp')
  have hu := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) ht.1 (sub_nonpos.mpr hp')
  unfold a b
  refine ⟨?_,mul_le_of_le_one_left (by positivity) hp',?_⟩
  · linarith [mul_le_mul_of_nonneg_left hl (mul_pos hp hk).le]
  · linarith [mul_le_mul_of_nonneg_left hu hk.le]

end P21481

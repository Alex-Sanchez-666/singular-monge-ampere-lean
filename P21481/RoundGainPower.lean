import P21481.PowerDualMax
open Set Metric Filter Topology
namespace P21481

theorem round_gain_power {k : ℕ} (hk : 0 < k) (D : ℝ) :
    ∃ c : ℝ, (0 < D → 0 < c) ∧ ∀ r H : ℝ, 0 ≤ r → 0 ≤ H →
      IsLUB ((fun v : Ioi (0:ℝ) =>
        D * ((1/2)*v.val^((k:ℝ)+1)⁻¹ * r) - v.val) '' univ) H →
      H = c * r^(1+1/(k:ℝ)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hz (r H : ℝ) (hr : 0 ≤ r) (hH : 0 ≤ H)
      (hl : IsLUB ((fun v : Ioi (0:ℝ) =>
        D * ((1/2)*v.val^((k:ℝ)+1)⁻¹ * r) - v.val) '' univ) H)
      (h : D*r ≤ 0) : H = 0 := by
    apply le_antisymm _ hH
    apply hl.2
    rintro _ ⟨v,_,rfl⟩
    have hv : 0 < v.val := v.property
    have hp : 0 ≤ 1/2*v.val^((k:ℝ)+1)⁻¹ := by positivity
    linarith [mul_nonpos_of_nonpos_of_nonneg h hp]
  by_cases hd : 0 < D
  case neg =>
    refine ⟨0,fun h => (hd h).elim,fun r H hr hH hl => ?_⟩
    rw [zero_mul]
    exact hz r H hr hH hl (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) hr)
  let a := (D/2/((k:ℝ)+1))^(1/(k:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a^k = D/2/((k:ℝ)+1) := by
    unfold a
    rw [← Real.rpow_mul_natCast (by positivity),one_div_mul_cancel hk'.ne',Real.rpow_one]
  refine ⟨a*(D/2)-a^(k+1),?_,?_⟩
  · intro _
    rw [pow_succ,ha',mul_comm a]
    apply sub_pos.mpr
    exact mul_lt_mul_of_pos_right (div_lt_self (by positivity) (by linarith)) ha
  intro r H hr hH hl
  rcases hr.eq_or_lt with h|h
  · rw [hz r H hr hH hl (by rw [← h,mul_zero]),← h,Real.zero_rpow (by positivity : 1+1/(k:ℝ) ≠ 0),
      mul_zero]
  let b := a*r^(1/(k:ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b^k = a^k*r := by
    unfold b
    rw [mul_pow,← Real.rpow_mul_natCast h.le,one_div_mul_cancel hk'.ne',Real.rpow_one]
  have he : D/2*r = ((k:ℝ)+1)*b^k := by
    rw [hb',ha']
    field_simp
  have hm : H = b*(D/2*r) - b^(k+1) := by
    apply le_antisymm
    · apply hl.2
      rintro _ ⟨v,_,rfl⟩
      have hv : 0 < v.val := v.property
      have hpow : (v.val^((k:ℝ)+1)⁻¹)^(k+1) = v.val := by
        rw [← Real.rpow_mul_natCast hv.le,Nat.cast_add,Nat.cast_one,inv_mul_cancel₀ (by positivity),
          Real.rpow_one]
      have hmax := power_dual_max hk hb
        (by positivity : 0 ≤ v.val^((k:ℝ)+1)⁻¹) he
      rw [hpow] at hmax
      linarith
    have hv : 0 < b^(k+1) := by positivity
    have hs := hl.1 (mem_image_of_mem _ (mem_univ (⟨b^(k+1),hv⟩ : Ioi (0:ℝ))))
    change D * ((1/2)*(b^(k+1))^((k:ℝ)+1)⁻¹ * r) - b^(k+1) ≤ H at hs
    rw [← Real.rpow_natCast_mul hb.le,Nat.cast_add,Nat.cast_one,mul_inv_cancel₀ (by positivity),
      Real.rpow_one] at hs
    linarith
  rw [hm,pow_succ b,hb',pow_succ a,Real.rpow_add h,Real.rpow_one]
  unfold b
  ring

end P21481

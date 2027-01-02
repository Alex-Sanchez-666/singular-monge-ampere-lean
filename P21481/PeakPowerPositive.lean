import P21481.AngularLaplacianPair
open Set
namespace P21481
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

theorem peak_power_positive (J : C(Y,ℝ) →L[ℝ] ℝ)
    (hp : ∀ H : C(Y,ℝ), (∀ y, 0 ≤ H y) → (∃ y, 0 < H y) → 0 < J H)
    (F G : C(Y,ℝ)) (p : Y) (hf : 0 < F p) (hg : G p = 2)
    (hb : ∀ y, 0 ≤ G y ∧ G y ≤ 2) (hs : ∀ y, G y = 2 → y = p) :
    ∃ n : ℕ, 0 < J (G^n * F) := by
  have hex : ∃ b : ℝ, 1 ≤ b ∧ b < 2 ∧ ∀ y, F y ≤ 0 → G y ≤ b := by
    let K := {y | F y ≤ 0}
    have hk : IsCompact K := (isClosed_le F.continuous continuous_const).isCompact
    rcases K.eq_empty_or_nonempty with he|he
    · exact ⟨1,le_rfl,by norm_num,fun y hy => False.elim (by
        have : y ∈ K := hy
        simp [he] at this)⟩
    obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn he G.continuous.continuousOn
    have ht : G x < 2 := (hb x).2.lt_of_ne fun h => by
      have hx' : F x ≤ 0 := hx
      rw [hs x h] at hx'
      exact hf.not_ge hx'
    exact ⟨max 1 (G x), le_max_left _ _, max_lt (by norm_num) ht,
      fun _ hy => (hm hy).trans (le_max_right _ _)⟩
  obtain ⟨b,hb1,hb2,hneg⟩ := hex
  obtain ⟨c,hbc,hc⟩ := exists_between hb2
  have hbp : 0 < b := by linarith
  let W : C(Y,ℝ) := ⟨fun y => max (G y - c) 0 * max (F y) 0, by fun_prop⟩
  have hw : 0 < J W := hp W (fun _ => mul_nonneg (le_max_right _ _) (le_max_right _ _))
    ⟨p,mul_pos (lt_max_of_lt_left (sub_pos.mpr (hg.symm ▸ hc))) (lt_max_of_lt_left hf)⟩
  let B := ‖F‖ • (1 : C(Y,ℝ))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (J B / J W) ((one_lt_div hbp).mpr hbc)
  rw [div_pow,div_lt_div_iff₀ hw (pow_pos hbp n)] at hn
  have he : 0 < J ((G^n * F + (b^n) • B) - (c^n) • W) ∨
      J ((G^n * F + (b^n) • B) - (c^n) • W) = 0 := by
    let H := (G^n * F + (b^n) • B) - (c^n) • W
    have hH (y : Y) : 0 ≤ H y := by
      change 0 ≤ G y ^ n * F y + b^n * (‖F‖ * 1) - c^n * (max (G y-c) 0 * max (F y) 0)
      rw [mul_one,sub_nonneg]
      have h0 := (hb y).1
      have h1 := (hb y).2
      rcases le_total (F y) 0 with h|h
      · rw [max_eq_right h,mul_zero,mul_zero]
        have hnorm := (abs_le.mp (show |F y| ≤ ‖F‖ by
          simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm y)).1
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (hneg y h) n)
          (norm_nonneg F),mul_le_mul_of_nonneg_left hnorm (pow_nonneg h0 n)]
      rw [max_eq_left h]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rcases le_total (G y) c with h'|h'
      · rw [max_eq_right (sub_nonpos.mpr h'),zero_mul,mul_zero]
        exact mul_nonneg (by positivity) h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
        (pow_nonneg (hbp.trans hbc).le n) (max_le (by linarith) zero_le_one)).trans
        (pow_le_pow_left₀ (hbp.trans hbc).le h' n)) h
    by_cases h : ∃ y, 0 < H y
    · exact Or.inl (hp H hH h)
    have hz : H = 0 := by
      ext y
      exact le_antisymm (not_lt.mp fun hy => h ⟨y,hy⟩) (hH y)
    exact Or.inr (show J H = 0 by rw [hz,map_zero])
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at he
  exact ⟨n,by rcases he with h|h <;> linarith⟩
end P21481

import P21481.ShortCoreRate
open Filter Topology
namespace P21481

theorem dyadic_diameter_bound (D : ℝ → ℝ) (hn : ∀ t, 0 ≤ D t)
    (hm : ∀ t > (0:ℝ), ∀ s ≥ t, D t ≤ D s)
    {r α : ℝ} (hr : 0 < r) (ha : 0 < α)
    (hs : ∀ᶠ t : ℝ in atTop, (1-t^(-α)/r)*D (2*t) ≤ D t) :
    ∃ C > (0:ℝ), ∀ t > (0:ℝ), D t ≤ C := by
  let q := (2:ℝ)^(-α)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have hq0 : 0 < q := by unfold q; positivity
  let A := r⁻¹/(1-q)
  have hA := div_pos (inv_pos.mpr hr) (sub_pos.mpr hq)
  change 0 < A at hA
  have he : A - A*q = r⁻¹ := by
    rw [show A - A*q = A*(1-q) by ring]
    exact div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
  have hlim : Tendsto (fun t : ℝ => A*t^(-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop ha).const_mul A
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (hs.and (hlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))))
  have h0 := (hT T le_rfl).1
  let C := 2*D T + 1
  have hc : 0 < C := by unfold C; linarith [hn T]
  have aux (n : ℕ) : T ≤ 2^n*T ∧ D (2^n*T) ≤ (1-A*(2^n*T)^(-α))*C := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      refine ⟨le_rfl,?_⟩
      have h := (hT T le_rfl).2.2
      calc
        _ ≤ (1/2)*C := by unfold C; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hc.le
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      let t := 2^n*T
      obtain ⟨ht,hstep,hsmall⟩ := hT t ih.1
      refine ⟨ih.1.trans (show t ≤ 2*t by linarith),?_⟩
      have hp : 0 < t^(-α) := by positivity
      have hid : t^(-α)/r = A*t^(-α)-A*q*t^(-α) := by
        rw [← sub_mul,he,div_eq_mul_inv,mul_comm]
      have hp' : 0 < 1-t^(-α)/r := by
        rw [hid]
        linarith [mul_pos (mul_pos hA hq0) hp]
      apply le_of_mul_le_mul_left _ hp'
      refine hstep.trans (ih.2.trans ?_)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hc.le
      change 1-A*t^(-α) ≤ (1-t^(-α)/r)*(1-A*(2*t)^(-α))
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le]
      change 1-A*t^(-α) ≤ (1-t^(-α)/r)*(1-A*(q*t^(-α)))
      linarith [mul_pos (div_pos hp hr) (mul_pos hA (mul_pos hq0 hp))]
  refine ⟨C,hc,?_⟩
  intro t ht
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (t/T) (show (1:ℝ) < 2 by norm_num)
  refine (hm t ht _ ((div_lt_iff₀ h0).mp hn').le).trans ((aux n).2.trans ?_)
  exact mul_le_of_le_one_left hc.le (sub_le_self _ (by positivity))

end P21481

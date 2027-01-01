import P21481.DyadicDiameterBound
open Filter Topology
namespace P21481

theorem subpower_of_doubling {S : ℝ → ℝ}
    (hm : ∀ t > (0:ℝ), ∀ s ≥ t, S t ≤ S s)
    (hp : ∀ᶠ t in atTop, 0 < S t)
    (hl : Tendsto (fun t => S (2*t)/S t) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ t in atTop, S t ≤ C*t^δ := by
  have hq : 1 < (2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (hp.and (hl.eventually (eventually_lt_nhds hq))))
  have ht := (hT T le_rfl).1
  let C := S (2*T)/T^δ
  have hc : 0 < C := div_pos (hT (2*T) (by linarith)).2.1 (by positivity)
  have base (t) (h : T ≤ t) (h' : t ≤ 2*T) : S t ≤ C*t^δ := by
    exact (hm t (ht.trans_le h) _ h').trans
      ((div_mul_cancel₀ (S (2*T)) (by positivity : T^δ ≠ 0)).ge.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le h hδ.le) hc.le))
  have aux (n : ℕ) : ∀ t ≥ T, t ≤ 2^n*T → S t ≤ C*t^δ := by
    induction n with
    | zero =>
      intro t h h'
      rw [pow_zero,one_mul] at h'
      exact base t h (by linarith)
    | succ n ih =>
      intro t h h'
      rcases le_total t (2*T) with hu|hu
      · exact base t h hu
      rw [pow_succ',mul_assoc] at h'
      have hh : T ≤ t/2 := by linarith
      have hs := (hT _ hh).2
      have he := (div_lt_iff₀ hs.1).mp hs.2
      calc
        S t = S (2*(t/2)) := by ring_nf
        _ ≤ 2^δ * S (t/2) := he.le
        _ ≤ 2^δ * (C*(t/2)^δ) :=
          mul_le_mul_of_nonneg_left (ih _ hh (by linarith)) (by positivity)
        _ = C*t^δ := by
          rw [mul_left_comm,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ t/2)]
          ring_nf
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop T] with t h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/T) (show (1:ℝ) < 2 by norm_num)
  exact aux n t h ((div_lt_iff₀ ht).mp hn).le

end P21481

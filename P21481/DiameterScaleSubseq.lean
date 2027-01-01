import P21481.SplitDiameterPowerUpper
open Set Metric Filter Topology
namespace P21481

theorem diameter_scale_subseq {a t : ℕ → ℝ} {k : ℕ} {C : ℝ}
    (ht : ∀ i, 0 < t i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ᶠ i in atTop, a i^(k+1) ≤ C*t i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : ℝ,
      Tendsto (fun i => a (φ i)*(t (φ i))^((k:ℝ)/(k+1))/t (φ i)) atTop (𝓝 D) := by
  let q := fun i => a i*(t i)^((k:ℝ)/(k+1))/t i
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  have hh (i : ℕ) (hi : N ≤ i) : q i ∈ Icc 0 (C^(1/((k+1:ℕ):ℝ))) := by
    have hp := ht i
    have ha' := ha i
    have hn : 0 ≤ q i := by unfold q; positivity
    refine ⟨hn,root_bound (Nat.succ_pos _) hn ?_⟩
    unfold q
    rw [div_pow,mul_pow,← Real.rpow_mul_natCast hp.le,Nat.cast_succ,
      div_mul_cancel₀ _ (by positivity),Real.rpow_natCast,div_le_iff₀ (by positivity),
      pow_succ (t i) k]
    exact (mul_le_mul_of_nonneg_right (hN i hi) (pow_nonneg hp.le k)).trans_eq (by ring)
  obtain ⟨D,_,φ,hφ,hD⟩ := isCompact_Icc.tendsto_subseq
    (fun i => hh (i+N) (by omega))
  exact ⟨fun i => φ i+N,fun _ _ h => Nat.add_lt_add_right (hφ h) N,D,hD⟩

end P21481

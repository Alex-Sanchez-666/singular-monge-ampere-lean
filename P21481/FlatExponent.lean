import P21481.FlatBalance
open Set Metric Filter Topology
namespace P21481

noncomputable def flatExponent (d j : ℕ) : ℝ := 2 * ((d:ℝ)-j) / ((d:ℝ)-2*j)

theorem flat_exponent_eq {d j : ℕ} (hj : 2*j < d) :
    flatExponent d j = (d:ℝ) / (d-2*j:ℕ) + 1 := by
  have hp : 2*(j:ℝ) < d := by exact_mod_cast hj
  rw [flatExponent,Nat.cast_sub hj.le,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [(sub_pos.mpr hp).ne']
  ring

theorem flat_exponent_gt {d j : ℕ} (hj : 2*j < d) (hj' : 0 < j) :
    2 < flatExponent d j := by
  have hp : 2*(j:ℝ) < d := by exact_mod_cast hj
  have h : (0:ℝ) < j := by exact_mod_cast hj'
  rw [flatExponent,lt_div_iff₀ (sub_pos.mpr hp)]
  linarith

theorem flat_power_small {α A δ : ℝ} (hp : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, A * r^α < δ := by
  have hc : ContinuousAt (fun r : ℝ => A * r^α) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))
  exact hc.continuousWithinAt.eventually (gt_mem_nhds (by
    simpa [Real.zero_rpow hp.ne'] using hδ : A * (0:ℝ)^α < δ))
end P21481

import P21481.ProjectedTestSqueeze
open Filter Topology
open scoped ENNReal
namespace P21481

theorem ennreal_approx_limit {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞} {C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      f n ≤ a + ENNReal.ofReal (C*ε) ∧ a ≤ f n + ENNReal.ofReal (C*ε)) :
    Tendsto f atTop (𝓝 a) := by
  have aux (x y : ℝ≥0∞) (hxy : x < y) :
      ∃ ε : ℝ, 0 < ε ∧ x + ENNReal.ofReal (C*ε) < y := by
    have ht : Tendsto (fun ε : ℝ => x + ENNReal.ofReal (C*ε)) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun ε : ℝ => x + ENNReal.ofReal (C*ε)) := continuous_const.add (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
      simpa using (hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact (hp.and (ht.eventually (gt_mem_nhds hxy))).exists
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨ε,he,hh⟩ := aux x a hx
    filter_upwards [h ε he] with n hn
    exact lt_of_not_ge fun hle => hh.not_ge (hn.2.trans (add_le_add hle le_rfl))
  intro y hy
  obtain ⟨ε,he,hh⟩ := aux a y hy
  filter_upwards [h ε he] with n hn
  exact hn.1.trans_lt hh
end P21481

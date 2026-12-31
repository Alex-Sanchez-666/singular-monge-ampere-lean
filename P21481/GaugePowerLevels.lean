import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_power_levels {D K : Set E} {G : E → ℝ} {d : ℕ} {β : ℝ}
    (hb : β = ((d:ℝ) + 1)⁻¹)
    (hg : ∀ z ∈ D, G z = gauge K z ^ β⁻¹)
    (he : ∀ v : ℝ, 0 < v → v ^ β • K =
      {z | (z,v) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}}) :
    (∀ z ∈ D, G z = gauge K z ^ (d+1)) ∧
    ∀ t : ℝ, 0 < t → t • K =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}} := by
  have hb' : β = ((↑(d+1 : ℕ) : ℝ))⁻¹ := by simpa using hb
  constructor
  · intro z hz
    rw [hg z hz,hb',inv_inv,Real.rpow_natCast]
  · intro t ht
    rw [← he _ (by positivity),hb',Real.pow_rpow_inv_natCast ht.le (Nat.succ_ne_zero d)]

end P21481

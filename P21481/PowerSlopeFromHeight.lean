import P21481.GaugeSlopeFromHeight
import P21481.PowerTangentReal
import P21481.GaugePowerFactor
import P21481.ConvexOnOfSlopes
import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem power_slope_from_height (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {b : ℝ} (hb : 1 ≤ b) {y : E} (hy : y ∈ D) (hp : 0 < G y)
    {x : E} (hx : x ∈ slopes D G y) :
    (b / (d+1:ℝ) * G y ^ (b/(d+1:ℝ)-1)) • x ∈
      slopes D (fun z => gauge (K:Set E) z ^ b) y := by
  have ht : 0 < gauge (K:Set E) y := by
    by_contra! hn
    rw [hg _ hy,le_antisymm hn (gauge_nonneg _),zero_pow (Nat.succ_ne_zero d)] at hp
    exact lt_irrefl _ hp
  have hh := power_slope_real hb (fun z _ => gauge_nonneg z) ht
    (gauge_slope_from_height K ho hd hg he hy ht hx)
  rwa [smul_smul,gauge_power_ratio ht,← hg _ hy] at hh

theorem gauge_power_convex [FiniteDimensional ℝ E] (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {b : ℝ} (hb : 1 ≤ b) : ConvexOn ℝ D (fun z => gauge (K:Set E) z ^ b) := by
  apply convex_on_of_slopes hc.1
  intro y hy
  by_cases hp : 0 < G y
  · obtain ⟨x,hx⟩ := slopes_nonempty ho hc hy
    exact ⟨_,power_slope_from_height K ho hd hg he hb hy hp hx⟩
  have hz : gauge (K:Set E) y = 0 := by
    by_contra hn
    exact hp ((hg _ hy).trans_gt (pow_pos (lt_of_le_of_ne (gauge_nonneg _) (Ne.symm hn)) _))
  refine ⟨0, fun z _ => ?_⟩
  have hb0 := zero_lt_one.trans_le hb
  simpa [hz,Real.zero_rpow hb0.ne'] using
    (Real.rpow_nonneg (gauge_nonneg (s := (K:Set E)) z) b)

end P21481

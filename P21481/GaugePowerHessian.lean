import P21481.PowerHessianChain
import P21481.PowerSlopeFromHeight
import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem gauge_power_hessian (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {b : ℝ} (hb : 1 ≤ b) {y z : E} (hy : y ∈ D)
    (hp : 0 < gauge (K:Set E) y) (hG : DifferentiableAt ℝ G y)
    {A C : E →L[ℝ] E} (hA : SecondExpansion G y (gradient G y) A)
    (hC : SecondExpansion (fun u => gauge (K:Set E) u ^ b) y z C) :
    let ρ := gauge (K:Set E) y
    let q := (d+1:ℝ)
    let x := gradient G y
    ∀ v, C v = (b / q * ρ ^ (b-q)) •
      (A v + ((b/q-1) / ρ^q * ⟪x,v⟫) • x) := by
  have h := power_hessian_chain (a := b / (d+1:ℝ)) ho hy hc
    (by rw [hg _ hy]; positivity) hG rfl hA hC
    (fun _ hu hpu _ hp' => power_slope_from_height K ho hd hg he hb hu hpu hp')
  intro ρ q x v
  rw [h,hg _ hy,gauge_power_factor hp]
  simp [q,x,ρ,Real.rpow_add hp,pow_succ]

end P21481

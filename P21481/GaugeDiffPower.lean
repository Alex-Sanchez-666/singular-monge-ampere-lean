import P21481.HomogeneousPair
import P21481.GaugePosOnRay
import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem gauge_diff_from_power {D K : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D) (hg : ∀ z ∈ D, G z = gauge K z ^ (d+1))
    {y : E} (hy : y ∈ D) (hp : 0 < gauge K y) (hd : DifferentiableAt ℝ G y) :
    DifferentiableAt ℝ (gauge K) y := by
  have hn : G y ≠ 0 := by rw [hg y hy]; positivity
  have h : DifferentiableAt ℝ (fun z => G z ^ ((↑(d+1 : ℕ) : ℝ)⁻¹)) y :=
    hd.rpow_const (Or.inl hn)
  apply h.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hy] with z hz
  rw [hg z hz,Real.pow_rpow_inv_natCast (gauge_nonneg _) (Nat.succ_ne_zero d)]

end P21481

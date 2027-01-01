import P21481.PlaneAverageBound
import P21481.PlaneFluxZero
import P21481.PlaneFluxInfty
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

/-- Both Green boundary terms vanish for the averaged vertical potential. -/
theorem planeFlux_limits {c P C : ℝ} (hc : 0 < c) (hp : 1 < P) (hC : 0 ≤ C)
    {H : ℝ → ℝ → ℝ} (hd : ∀ p, Differentiable ℝ (H p))
    (hz : ∀ p, ContinuousAt (deriv (H p)) 0)
    (hm : ∀ y, StronglyMeasurable (fun p => H p y))
    (hn : ∀ y, StronglyMeasurable (fun p => deriv (H p) y))
    (hb : PlaneHeightGrowth c C H) :
    let G := fun y => ∫ p, planeFlux c P (planeAverage H) p y
    Tendsto G (𝓝[>] 0) (𝓝 0) ∧ Tendsto G atTop (𝓝 0) := by
  intro G
  constructor
  · refine planeFlux_zero (C:=4*C) hc hp (fun y _ => planeAverage_measurable hd hm hn y)
      ?_ (fun p => planeAverage_trace_zero p (hd p) (hz p))
    have hh : Continuous (fun y : ℝ => Real.sqrt (4*c*y)) := by fun_prop
    have ht : Tendsto (fun y : ℝ => Real.sqrt (4*c*y)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with y hy h
    intro p
    have hs : Real.sqrt (1+|p|+Real.sqrt (4*c*y)) ≤ 2*(1+|p|) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [abs_nonneg p,sq_nonneg |p|]⟩
    exact (planeAverage_bound hc hC hd hb hy p).trans
      ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*C)).trans_eq (by ring))
  refine planeFlux_infty (C:=2*C) hc hp (by positivity) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  exact planeAverage_bound hc hC hd hb hy

end
end P21481

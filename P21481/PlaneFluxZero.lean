import P21481.PlaneFluxLower
import P21481.PlaneFluxMeasurable
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeFlux_zero {c P C : ℝ} (hc : 0 < c) (hp : 1 < P)
    {B : ℝ → ℝ → ℝ}
    (hme : ∀ y > 0, StronglyMeasurable (fun p => B p y) ∧
      StronglyMeasurable (fun p => deriv (B p) y))
    (hb : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ p, planeTrace B p y ≤ C*(1+|p|))
    (hz : ∀ p, Tendsto (planeTrace B p) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y => ∫ p, planeFlux c P B p y) (𝓝[>] 0) (𝓝 0) := by
  have hsmall : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y ∧ Real.sqrt (4*c*y) ≤ 1 := by
    have hh : Continuous (fun y : ℝ => Real.sqrt (4*c*y)) := by fun_prop
    have ht : Tendsto (fun y : ℝ => Real.sqrt (4*c*y)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with y hy h
    exact ⟨hy,h.le⟩
  let A := 3248*(P^2+1)
  have hi := (planeWeight_mass one_pos).1.const_mul (A*C)
  have ht : Tendsto (fun y => ∫ p, planeFlux c P B p y) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => A*C*planeWeight 1 p)
      ?_ ?_ hi ?_
    · filter_upwards [hsmall] with y hy
      exact (planeFlux_measurable hc hp hy.1 (hme y hy.1).1 (hme y hy.1).2).aestronglyMeasurable
    · filter_upwards [hsmall,hb] with y hy h
      refine Eventually.of_forall fun p => ?_
      have hk := planeK_pos (pow_pos (zero_lt_one : (0:ℝ)<1) 2) p
      refine (planeFlux_lower_le hc hp hy.1 hy.2 B p).trans
        ((mul_le_mul_of_nonneg_left (h p) (by positivity)).trans_eq ?_)
      unfold A planeWeight
      ring
    refine Eventually.of_forall fun p => ?_
    have hl := (hz p).const_mul (A*planeK (1^2) p)
    rw [mul_zero] at hl
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hsmall] with y hy
    exact planeFlux_lower_le hc hp hy.1 hy.2 B p
  simpa using ht

end
end P21481

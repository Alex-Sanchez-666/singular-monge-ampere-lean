import P21481.HeightAntitoneOfMoment
import P21481.HeightRatioOfStationary
import Mathlib.Analysis.Calculus.MeanValue
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem power_ratio_constant {H : ℝ → ℝ} {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : ContinuousOn H (Ioi 0))
    (h : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, s < t →
      β * H t / t ≤ (H t - H s) / (t-s) ∧ (H t - H s) / (t-s) ≤ β * H s / s) :
    H b / b ^ β = H a / a ^ β := by
  have hd (s : ℝ) (hs : s ∈ Ico a b) :
      HasDerivWithinAt H (β * H s / s) (Ioi s) s := by
    have hp := ha.trans_le hs.1
    have ht := hc.continuousAt (isOpen_Ioi.mem_nhds hp)
    have hl : Tendsto (fun t => β * H t / t) (𝓝[>] s) (𝓝 (β * H s / s)) :=
      ((tendsto_const_nhds.mul ht).div tendsto_id hp.ne').mono_left nhdsWithin_le_nhds
    rw [hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s by simp)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with t ht hb
      rw [slope_def_field]
      exact (h s hs t ⟨hs.1.trans (le_of_lt ht),hb⟩ ht).1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with t ht hb
    rw [slope_def_field]
    exact (h s hs t ⟨hs.1.trans (le_of_lt ht),hb⟩ ht).2
  have hp (x : ℝ) (hx : x ∈ Icc a b) := ha.trans_le hx.1
  have hcont : ContinuousOn (fun x => H x / x ^ β) (Icc a b) :=
    (hc.mono (fun x hx => hp x hx)).div
      (continuousOn_id.rpow_const (fun x hx => Or.inl (hp x hx).ne'))
      (fun x hx => (Real.rpow_pos_of_pos (hp x hx) β).ne')
  refine constant_of_has_deriv_right_zero hcont ?_ b (right_mem_Icc.mpr hab)
  intro s hs
  have hs' := ha.trans_le hs.1
  have ht := (hasDerivAt_id' s).rpow_const (p := β) (Or.inl hs'.ne')
  apply ((hd s hs).fun_div ht.hasDerivWithinAt (Real.rpow_pos_of_pos hs' β).ne').Ici_of_Ioi.congr_deriv
  rw [Real.rpow_sub_one hs'.ne']
  ring

end P21481

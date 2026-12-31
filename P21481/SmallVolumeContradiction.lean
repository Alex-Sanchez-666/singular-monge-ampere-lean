import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import P21481.ProjectedConjugate
import P21481.Dyadic
import P21481.Contract
import P21481.SectionRankTail
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem small_volume_contradiction {γ l A B : ℝ} (hg : γ < 1) (hl : 0 < l)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, l * t ^ γ ≤ A*t*Real.log (Real.exp 1/t) + B*t) : False := by
  have hp : 0 < 1-γ := by linarith
  have ht : Tendsto (fun t : ℝ => t^(1-γ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((continuousAt_id.rpow_const (Or.inr hp.le) : ContinuousAt (fun t : ℝ => t^(1-γ)) 0).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hh := tendsto_log_mul_rpow_nhdsGT_zero hp
  have hu : Tendsto (fun t : ℝ => (A+B)*t^(1-γ) - A*(Real.log t*t^(1-γ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul (A+B)).sub (hh.const_mul A)
  obtain ⟨t,ht',ht1,hh'⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
    ((eventually_le_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds |>.and
      (hu (gt_mem_nhds hl)))).exists
  have ht0 : 0 < t := ht'
  have hm := h t ⟨ht0,ht1⟩
  rw [Real.log_div (Real.exp_ne_zero _) ht0.ne',Real.log_exp] at hm
  change (A+B)*t^(1-γ) - A*(Real.log t*t^(1-γ)) < l at hh'
  rw [Real.rpow_sub ht0,Real.rpow_one] at hh'
  field_simp at hh'
  linarith

end P21481

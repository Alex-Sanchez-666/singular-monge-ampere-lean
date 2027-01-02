import P21481.SchauderCompactDiff
import P21481.SchauderRadiusContinuous
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {x : E} {r R : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem schRadius_diff {c : ℝ} {B : E →L[ℝ] E}
    (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v) (hp : 0 < ∫ v, schProfile c B v ∂μ)
    {u : E → ℝ} (hr : 0 < r) (hu : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w) :
    let H := fderiv ℝ (gradient u)
    let k := schDilation μ (schProfile c B) x
    HasDerivAt (fun t => ∫ w, k t w • H w ∂μ)
      (∫ w, deriv (fun t => k t w) r • H w ∂μ) r := by
  intro H k
  obtain ⟨R,hR,hc⟩ := schHessian_neighborhood hr hu
  have ht (t) (h : t ∈ Icc (r/2) R) : 0 < t := lt_of_lt_of_le (by positivity) h.1
  apply schCompact_diff μ (F:=fun t w => k t w • H w)
    (G:=fun t w => deriv (fun s => k s w) t • H w) (x:=x) hr hR
  · exact fun t _ => (schDilation_smooth μ c B x t).continuous.continuousOn.smul hc
  · exact (schRadius_continuous μ hp hr x R).smul (hc.comp continuousOn_snd
      (fun _ h => h.2))
  · intro t h w hw
    have hn : w ∉ closedBall x t := fun hh => hw (closedBall_subset_closedBall h.2 hh)
    unfold k
    rw [schDilation_zero μ hl (ht t h) hn,schRadius_outside μ hl (ht t h) hn,zero_smul]
    exact ⟨rfl,rfl⟩
  · intro w t h
    have hd : DifferentiableAt ℝ (fun s => k s w) t :=
      (schRadius_raw (Module.finrank ℝ E) c B (w-x) (ht t h) hp).differentiableAt
    exact hd.hasDerivAt.smul_const (H w)

theorem schFrozen_derivative : SchauderFrozenDerivative μ := by
  intro a K N ha hk hn
  obtain ⟨C,hC,he⟩ := schRadius_bound μ a K N ha hk hn
  refine ⟨C,hC,?_⟩
  intro L B hL hs hb ht hq x r hr u J hJ hu H F M hM hm
  have hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v := fun v => (hq v).2.1
  obtain ⟨hp,hz⟩ := schProfile_mass μ ha hk hl (fun v => (hq v).2.2)
  exact ⟨_,schRadius_diff μ hl (hp.trans_le hz) (u:=u) hr (x:=x) (fun w hw => (hu w hw).1),
    he L B hL hs hb ht hq x r hr u J hJ hu M hM hm⟩

variable (E) in
omit [MeasurableSpace E] [BorelSpace E] in
theorem interior_schauder_proved : InteriorSchauderHalf E ∧ InteriorSchauderModulus E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact schEstimates_of_derivative (Measure.addHaar : Measure E)
    (schFrozen_derivative _)

end P21481

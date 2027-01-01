import P21481.PlaneOdeAsymptotic
import P21481.PlaneOdeDivergence
import P21481.PlaneLogPrimitive
open MeasureTheory Set Filter Topology
namespace P21481

theorem plane_balance_limit {A : ℝ → ℝ} (h : Continuous (fun P : ℝ => A (max 1 P)))
    (ha : ∀ᶠ P in atTop, 0 < A P)
    (hl : Tendsto (fun P => Real.log (A P)/Real.log P) atTop (𝓝 0))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ᶠ P in atTop, c ≤ Real.log P*A P)
    (hb : ∀ᶠ P in atTop, |A P*Real.log (P/A P) - 2*(∫ s in Ioc 1 P, A s/s)| ≤ C*(1+A P)) :
    ∃ b > (0:ℝ), Tendsto (fun P => A P/Real.log P) atTop (𝓝 (2*b)) := by
  let a := fun t => A (Real.exp t)
  have he := Real.tendsto_exp_atTop
  have hder : ∀ᶠ t in atTop, HasDerivAt (planeLogPrimitive A) (a t) t :=
    (eventually_ge_atTop 0).mono fun _ ht => (plane_log_primitive h ht).1
  have hj := plane_ode_divergence hc hder (by
    filter_upwards [he.eventually hd] with t ht
    rwa [Real.log_exp] at ht)
  have hlog : Tendsto (fun t => Real.log (a t)/t) atTop (𝓝 0) := by
    simpa [Function.comp_def,a] using hl.comp he
  have hbal : ∀ᶠ t in atTop,
      |a t*(t-Real.log (a t))-2*planeLogPrimitive A t| ≤ C*(1+a t) := by
    filter_upwards [he.eventually hb,he.eventually ha,eventually_ge_atTop 0] with t ht hp ht'
    rw [Real.log_div (Real.exp_pos t).ne' hp.ne',Real.log_exp,
      ← (plane_log_primitive h ht').2] at ht
    exact ht
  obtain ⟨b,hb',_,hu⟩ := plane_ode_asymptotic hC hder hj (he.eventually ha) hlog hbal
  refine ⟨b,hb',(hu.comp Real.tendsto_log_atTop).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with P hp
  simp [a,Real.exp_log hp]
end P21481

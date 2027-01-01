import P21481.PlaneTraceZero
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def planeAverage (H : ℝ → ℝ → ℝ) (p y : ℝ) :=
  (H p y + H p (-y))/2 - H p 0

theorem planeAverage_zero (H : ℝ → ℝ → ℝ) (p : ℝ) : planeAverage H p 0 = 0 := by
  simp only [planeAverage,neg_zero]
  ring

theorem planeAverage_dy {H : ℝ → ℝ → ℝ} (p : ℝ) (hd : Differentiable ℝ (H p)) (y : ℝ) :
    HasDerivAt (planeAverage H p) ((deriv (H p) y - deriv (H p) (-y))/2) y := by
  have hn : HasDerivAt (fun t => H p (-t)) (-(deriv (H p) (-y))) y := by
    simpa only [Function.comp_def,mul_neg_one] using
      (hd (-y)).hasDerivAt.comp y (hasDerivAt_id' y).neg
  rw [sub_eq_add_neg]
  exact (((hd y).hasDerivAt.add hn).div_const 2).sub_const (H p 0)

theorem planeAverage_trace_zero {H : ℝ → ℝ → ℝ} (p : ℝ) (hd : Differentiable ℝ (H p))
    (hc : ContinuousAt (deriv (H p)) 0) :
    Tendsto (planeTrace (planeAverage H) p) (𝓝[>] 0) (𝓝 0) := by
  apply planeTrace_zero p (planeAverage_zero H p)
  · simpa only [neg_zero,sub_self,zero_div] using planeAverage_dy p hd 0
  rw [show deriv (planeAverage H p) = _ from funext fun y => (planeAverage_dy p hd y).deriv]
  have h : ContinuousAt (fun y => deriv (H p) (-y)) 0 :=
    (show ContinuousAt (deriv (H p)) (-(0:ℝ)) by simpa using hc).comp continuousAt_id.neg
  exact (hc.sub h).div_const 2

theorem planeAverage_measurable {H : ℝ → ℝ → ℝ} (hd : ∀ p, Differentiable ℝ (H p))
    (hm : ∀ y, StronglyMeasurable (fun p => H p y))
    (hn : ∀ y, StronglyMeasurable (fun p => deriv (H p) y)) (y : ℝ) :
    StronglyMeasurable (fun p => planeAverage H p y) ∧
      StronglyMeasurable (fun p => deriv (planeAverage H p) y) := by
  simp_rw [fun p => (planeAverage_dy p (hd p) y).deriv]
  exact ⟨((((hm y).measurable.add (hm (-y)).measurable).div_const 2).sub (hm 0).measurable).stronglyMeasurable,
    (((hn y).measurable.sub (hn (-y)).measurable).div_const 2).stronglyMeasurable⟩

end
end P21481

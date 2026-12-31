import P21481.ExceptionalSetTest
import P21481.EnnrealApproxLimit
import P21481.EvenPoleUniform
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem even_pole_approx (ν : ℕ → Measure E) (hm : ∀ i, ν i (ball 0 1) = 1)
    {e : E} (he : ‖e‖ = 1)
    (ht : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in atTop,
      ν n {x | ‖x‖ < 1 ∧ δ < ‖x - ⟪e,x⟫ • e‖} ≤ ENNReal.ofReal ε)
    {f : E → ℝ} (hf : Continuous f) (hev : ∀ x, f (-x) = f x)
    (hz : ∀ x, 1 ≤ ‖x‖ → f x = 0)
    {a : ℝ≥0∞} (ha : ∀ i, ∫⁻ x, ENNReal.ofReal (f (‖x‖ • e)) ∂ν i = a) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂ν i) atTop (𝓝 a) := by
  let g := fun x : E => f (‖x‖ • e)
  have hg : Continuous g := hf.comp (continuous_norm.smul continuous_const)
  obtain ⟨M,hM,hbound⟩ := ((isCompact_closedBall (0:E) 1).image hf).isBounded.exists_pos_norm_le
  have hb (x : E) : f x ≤ M := by
    rcases le_total 1 ‖x‖ with h|h
    · rw [hz x h]; exact hM.le
    exact (le_abs_self _).trans (hbound _ ⟨x,mem_closedBall_zero_iff.mpr h,rfl⟩)
  apply ennreal_approx_limit (C:=1+M)
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := even_pole_uniform hf hev he hε
  let B := {x : E | ‖x‖ < 1 ∧ δ < ‖x - ⟪e,x⟫ • e‖}
  have hB : MeasurableSet B := ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (show Continuous (fun x : E => ‖x - ⟪e,x⟫ • e‖) by fun_prop))).measurableSet
  filter_upwards [ht δ ε hδ hε] with i hi
  have hnear (x : E) (hx : x ∈ ball 0 1) (hy : x ∉ B) : |f x - g x| < ε :=
    hu x (mem_ball_zero_iff.mp hx) (le_of_not_gt fun h => hy ⟨mem_ball_zero_iff.mp hx,h⟩)
  rw [← ha i]
  constructor
  · apply exceptional_set_test_bound (ν i) measurableSet_ball hB (hm i) hε hM.le hi f g hg.measurable
      (fun x hx => hz x (le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h))) hb
    intro x hx hy
    linarith [(abs_lt.mp (hnear x hx hy)).2]
  · apply exceptional_set_test_bound (ν i) measurableSet_ball hB (hm i) hε hM.le hi g f hf.measurable
      _ (fun _ => hb _)
    · intro x hx hy
      linarith [(abs_lt.mp (hnear x hx hy)).1]
    intro x hx
    apply hz
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
    exact le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
end P21481

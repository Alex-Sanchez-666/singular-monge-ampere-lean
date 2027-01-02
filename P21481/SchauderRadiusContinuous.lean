import P21481.SchauderRadiusBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {x : E} {r R : ℝ}

variable [MeasurableSpace E] (μ : Measure E) {c : ℝ} {B : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem schRadius_outside (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v)
    (hr : 0 < r) {w : E} (hw : w ∉ closedBall x r) :
    deriv (fun t => schDilation μ (schProfile c B) x t w) r = 0 := by
  have hd : r < dist w x := lt_of_not_ge (fun h => hw (mem_closedBall.mpr h))
  have he : (fun t => schDilation μ (schProfile c B) x t w) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hr hd] with t ht
    exact schDilation_zero μ hl ht.1 (fun h => ht.2.not_ge (mem_closedBall.mp h))
  rw [he.deriv_eq,deriv_const]

omit [FiniteDimensional ℝ E] in
theorem schRadius_continuous (hp : 0 < ∫ v, schProfile c B v ∂μ)
    (hr : 0 < r) (x : E) (R : ℝ) :
    ContinuousOn (fun p : ℝ × E =>
      deriv (fun t => schDilation μ (schProfile c B) x t p.2) p.1)
        (Icc (r/2) R ×ˢ closedBall x R) := by
  let d := Module.finrank ℝ E
  let Z := ∫ v, schProfile c B v ∂μ
  let q := fun p : ℝ × E => schQuad c B (p.1⁻¹ • (p.2-x))
  let S := Icc (r/2) R ×ˢ closedBall x R
  have ht (p : ℝ × E) (h : p ∈ S) : 0 < p.1 := lt_of_lt_of_le (by positivity) h.1.1
  have hv : ContinuousOn (fun p : ℝ × E => p.1⁻¹ • (p.2-x)) S :=
    (continuousOn_fst.inv₀ (fun p h => (ht p h).ne')).smul
      (continuousOn_snd.sub continuousOn_const)
  have hq : ContinuousOn q S :=
    continuousOn_const.mul ((B.continuous.comp_continuousOn hv).inner hv)
  have hd : Continuous (deriv schCut) :=
    (schCut.contDiff (n:=1)).continuous_deriv (by norm_num)
  have hc : ContinuousOn (fun p => -((d:ℝ)*schCut (q p) + 2*q p*deriv schCut (q p)) /
      (p.1 * (p.1^d * Z))) S := by
    apply ContinuousOn.div
    · exact ((continuousOn_const.mul (schCut.continuous.comp_continuousOn hq)).add
        ((continuousOn_const.mul hq).mul (hd.comp_continuousOn hq))).neg
    · fun_prop
    · intro p h
      exact (mul_pos (ht p h) (mul_pos (pow_pos (ht p h) _) hp)).ne'
  exact hc.congr fun p h => (schRadius_raw d c B (p.2-x) (ht p h) hp).deriv

end P21481

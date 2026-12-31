import P21481.HomogeneousBallOfFreeCenters
import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem joint_weight_finite (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hp : 0 < c) (hc' : c ≠ ∞)
    (hf : μ.withDensity w (D ∩ (K:Set E)) ≠ ∞)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(gauge (K:Set E) y ^ b))) ∂μ.withDensity w) ≠ ∞ := by
  have ht : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(t^b)))) := by fun_prop
  have hj := joint_angular_test μ K ho hc hw hm hd hg he hn hp ht
    (measurable_const : Measurable (fun _ : E => (1:ℝ)))
  simp only [ENNReal.ofReal_one,mul_one,one_div (bodyGain K _ 0),gauge_mass_integral hn hb] at hj
  have hi := reciprocal_support_finite μ K ho hc hw hm hd hg he hp hf
  rw [hj]
  exact ENNReal.mul_ne_top hc' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi)))

end P21481

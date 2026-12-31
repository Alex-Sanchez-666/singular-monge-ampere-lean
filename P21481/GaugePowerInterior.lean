import Mathlib.Analysis.Convex.Mul
import P21481.GaugeDomain
import P21481.GaugeFiniteConjugate
import P21481.HomogeneousBallOfWeightedVariance
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

theorem gauge_power_on_interior (hc : Convex ℝ K) (h0 : 0 ∈ K) (n : ℕ) :
    ConvexOn ℝ (interior (gaugeDomain K)) (fun x => gauge K x ^ n) := by
  have hh := gauge_convex_on_domain hc h0
  exact (hh.pow (fun _ _ => gauge_nonneg _) n).subset interior_subset hh.1.interior

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem log_concave_weight_measurable {D : Set E} {w : E → ℝ≥0∞}
    (ho : IsOpen D) (hw : ∀ z ∉ D, w z = 0)
    (hp : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hl : ConcaveOn ℝ D (fun x => Real.log (w x).toReal)) : Measurable w := by
  classical
  have hc := Real.continuous_exp.comp_continuousOn (hl.continuousOn ho)
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0:ℝ))) ho.measurableSet
  convert hm.ennreal_ofReal using 1
  ext1 x
  by_cases hx : x ∈ D
  · simp [hx,Real.exp_log (ENNReal.toReal_pos (hp x hx).1.ne' (hp x hx).2),
      ENNReal.ofReal_toReal (hp x hx).2]
  simp [hx,hw x hx]

end P21481

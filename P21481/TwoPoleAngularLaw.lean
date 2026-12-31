import P21481.TwoAtomOpen
import P21481.TwoPolePolar
import P21481.RankOneDirections
import P21481.AngularRepresentation
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem two_pole_angular_law (Q : E →L[ℝ] E) (hQ : ‖Q‖ = 1)
    {e : E} (he : ‖e‖ = 1) (hq : ∀ x, ⟪e,Q x⟫ • e = Q x)
    {m : ℝ} (hm : 0 < m) :
    ∃ α : Measure E, AngularRepresentation (LinearMap.range Q.toLinearMap)
      (ENNReal.ofReal m • twoPoleLaw e) α := by
  let c := ENNReal.ofReal m * (2:ℝ≥0∞)⁻¹
  have hc : 0 < c := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' (by norm_num)
  have ht : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  let α := c • (Measure.dirac e + Measure.dirac (-e))
  refine ⟨α,(two_atom_open hc isOpen_univ).mpr ⟨e,mem_univ _,by simp⟩,?_,?_,
    fun f hf => two_pole_polar e _ hf⟩
  · unfold α
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ht (by simp)
  intro U ho
  rw [rank_one_directions Q hQ he hq]
  exact two_atom_open hc ho
end P21481

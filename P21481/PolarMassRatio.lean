import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import P21481.LimitSupportMono
import P21481.NestedLimitSections
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def polarMass (α : Measure E) (B : ℝ → NonemptyCompacts E) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal v / ENNReal.ofReal (bodyGain (B v) θ 0) ∂α

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem polar_mass_ratio (α : Measure E) (B : ℝ → NonemptyCompacts E)
    (hm : ∀ θ, MonotoneOn (fun t => bodyGain (B t) θ 0) (Ioi 0))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ENNReal.ofReal s * polarMass α B t ≤ ENNReal.ofReal t * polarMass α B s := by
  unfold polarMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro θ
  dsimp only
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hm θ hs (hs.trans_le hst) hst))) zero_le) zero_le

end P21481

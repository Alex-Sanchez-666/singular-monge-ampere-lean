import P21481.ACOrderedBound
import P21481.PolarMassRatio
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

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem polar_mass_ac (α : Measure E) (B : ℝ → NonemptyCompacts E)
    (hm : ∀ θ, MonotoneOn (fun t => bodyGain (B t) θ 0) (Ioi 0))
    (hp : MonotoneOn (polarMass α B) (Ioi 0))
    (hf : ∀ t > 0, polarMass α B t ≠ ∞)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun v => (polarMass α B v).toReal) a b := by
  let P := fun v => (polarMass α B v).toReal
  have hb := ha.trans_le hab
  refine ac_of_ordered_bound hab (C := P b / a) (div_nonneg ENNReal.toReal_nonneg ha.le) ?_
  intro s hs t ht hst
  have hs' := ha.trans_le hs.1
  have ht' := ha.trans_le ht.1
  have hl : P s ≤ P t := ENNReal.toReal_mono (hf t ht') (hp hs' ht' hst)
  have hu : P s ≤ P b := ENNReal.toReal_mono (hf b hb) (hp hs' hb hs.2)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf s hs'))
    (polar_mass_ratio α B hm hs' hst)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs'.le,
    ENNReal.toReal_ofReal ht'.le] at h
  change s * P t ≤ t * P s at h
  refine ⟨hl,?_⟩
  change P t ≤ P s + P b / a * (t-s)
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hst)]

end P21481

import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heightValue_bounds (d : ℕ) {β γ v : ℝ} (hg : 0 ≤ γ) (hv : 0 < v)
    {I P M : ℝ≥0∞} (hf : M ≠ ∞)
    (hl : ENNReal.ofReal ((1/2:ℝ)^d) * M * ENNReal.ofReal (v/2) ≤ I)
    (hu : I ≤ M * ENNReal.ofReal v) (hp : P ≤ M) :
    (1+γ) * (1/2:ℝ)^(d+1) * (M.toReal / v^γ) ≤ heightValue β γ v I P ∧
    heightValue β γ v I P ≤ (1+γ) * (1+1/β^2) * (M.toReal / v^γ) := by
  have hf' := ENNReal.mul_ne_top hf (show ENNReal.ofReal v ≠ ∞ from ENNReal.ofReal_ne_top)
  have hlo := ENNReal.toReal_mono (ne_top_of_le_ne_top hf' hu) hl
  have hhi := ENNReal.toReal_mono hf' hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (1/2:ℝ)^d),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ v/2),ENNReal.toReal_ofReal hv.le] at hlo hhi
  have hl' : (1/2:ℝ)^(d+1) * M.toReal ≤ I.toReal / v := by
    rw [le_div_iff₀ hv,pow_succ]
    linarith
  have hu' := (div_le_iff₀ hv).mpr hhi
  have hh : 0 ≤ (1+γ) / v^γ := by positivity
  unfold heightValue
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (hl'.trans (le_add_of_nonneg_right (by positivity : 0 ≤ P.toReal / β^2))) hh)
    ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add hu' (div_le_div_of_nonneg_right (ENNReal.toReal_mono hf hp) (sq_nonneg β))) hh)
    (le_of_eq ?_)
  ring

end P21481

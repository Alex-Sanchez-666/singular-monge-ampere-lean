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

theorem ac_of_ordered_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : 0 ≤ C)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      f s ≤ f t ∧ f t ≤ f s + C * (t-s)) :
    AbsolutelyContinuousOnInterval f a b := by
  have H (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) (he : s ≤ t) :
      dist (f t) (f s) ≤ C * dist t s := by
    obtain ⟨hl,hu⟩ := h s hs t ht he
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr he)]
    linarith
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨C,hc⟩)
  rw [uIcc_of_le hab]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total t s with hst|hst
  · exact H t ht s hs hst
  rw [dist_comm (f s),dist_comm s]
  exact H s hs t ht hst

end P21481

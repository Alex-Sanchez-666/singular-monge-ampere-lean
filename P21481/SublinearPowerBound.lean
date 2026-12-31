import P21481.FiberPush
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace


theorem sublinear_power_bound {γ : ℝ} (hg : γ < 1) (hc : 0 ≤ γ) (A : ℝ) (ha : 0 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 1 ≤ t → A * t ^ γ - t ≤ M := by
  obtain ⟨v,hv,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hg)) (eventually_gt_atTop A))).exists
  have hv' := zero_lt_one.trans_le hv
  refine ⟨A * v ^ γ,by positivity,?_⟩
  intro t ht
  have ht' := zero_lt_one.trans_le ht
  rcases le_total t v with h | h
  · exact (sub_le_self _ ht'.le).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'.le h hc) ha)
  have he := (show A < v ^ (1-γ) from hh).trans_le
    (Real.rpow_le_rpow hv'.le h (sub_nonneg.mpr hg.le))
  rw [Real.rpow_sub ht',Real.rpow_one,lt_div_iff₀ (Real.rpow_pos_of_pos ht' γ)] at he
  exact (sub_nonpos.mpr he.le).trans (by positivity)

end P21481

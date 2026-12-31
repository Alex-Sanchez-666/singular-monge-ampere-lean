import P21481.WeightedVarianceOfExtended
import P21481.ShiftInverseTrace
import P21481.RemoveQuadraticWeight
import P21481.RegularizedVarianceBound
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem extended_variance_of_regularized (μ : Measure E)
    (h : RegularizedVarianceBound μ) : ExtendedVarianceBound μ := by
  intro A U V Z B ha hc hn hu hv lu lv lz he
  obtain ⟨R,hR⟩ := ha.exists_bound_of_continuousOn lz.choose_spec.continuous.continuousOn
  obtain ⟨x,hx⟩ := hn
  have hr := (norm_nonneg _).trans (hR x (interior_subset hx))
  refine remove_quadratic_weight _ lv.choose_spec.continuous lz.choose_spec.continuous hr
    ((ae_restrict_mem ha.measurableSet).mono hR) ?_
  intro δ hd
  refine h A U V Z B δ hd ha hc ⟨x,hx⟩ hu hv lu lv lz ?_
  filter_upwards [he] with y hy
  obtain ⟨C,L,hs,hp,hl,hb⟩ := hy
  have hp' (v : E) : 0 ≤ ⟪C v,v⟫ := by
    by_cases hz : v = 0
    · simp [hz]
    exact (hp v hz).le
  obtain ⟨T,ht,htr⟩ := shift_inverse_trace C.toLinearMap L
    (fderiv ℝ Z y).toLinearMap hs.1 hp' hl hd
  refine ⟨C,T,hs,hp',ht,le_trans ?_ hb⟩
  refine mul_le_mul ?_ (ENNReal.ofReal_le_ofReal htr) bot_le bot_le
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (by positivity)))

theorem weighted_variance_of_regularized (μ : Measure E)
    (h : RegularizedVarianceBound μ) : WeightedVarianceBound μ :=
  weighted_variance_of_extended μ (extended_variance_of_regularized μ h)

end P21481

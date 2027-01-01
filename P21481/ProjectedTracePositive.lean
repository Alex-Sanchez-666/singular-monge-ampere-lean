import P21481.CylinderLimitMass
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem projected_trace_positive (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) (hv : 0 < Module.finrank ℝ V)
    {d : ℝ} (hd : 0 < d) {H : E → ℝ}
    (hm : ∀ A, MeasurableSet A →
      (ENNReal.ofReal d • (singularRadialMeasure μ).map V.starProjection) A =
        μ (slopeImage univ H A)) (hn : ∀ x ∈ V, 0 ≤ H x) :
    ∃ x ∈ V, 0 < H x := by
  by_contra! h
  have hz (x) (hx : x ∈ V) : H x = 0 := le_antisymm (h x hx) (hn x hx)
  have hs : slopeImage univ H V ⊆ (Vᗮ : Set E) := by
    rintro y ⟨x,hx,hy⟩
    apply (V.mem_orthogonal' y).mpr
    intro z hZ
    have hp := hy (z+x) (mem_univ _)
    have hm' := hy (-z+x) (mem_univ _)
    rw [hz x hx,hz _ (V.add_mem hZ hx),add_sub_cancel_right] at hp
    rw [hz x hx,hz _ (V.add_mem (V.neg_mem hZ) hx),add_sub_cancel_right,inner_neg_right] at hm'
    linarith
  have hne : Vᗮ ≠ ⊤ := by
    intro he
    have hdim := V.finrank_add_finrank_orthogonal
    rw [he,finrank_top] at hdim
    omega
  have hzero := measure_mono_null hs (Measure.addHaar_submodule μ Vᗮ hne)
  rw [← hm _ V.closed_of_finiteDimensional.measurableSet,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply V.starProjection.continuous.measurable V.closed_of_finiteDimensional.measurableSet] at hzero
  have hp : 0 < singularRadialMeasure μ (V.starProjection ⁻¹' (V : Set E)) := by
    apply lt_of_lt_of_le _ (measure_mono (show ball (0:E) 1 ⊆ V.starProjection ⁻¹' (V : Set E)
      from fun x _ => V.starProjection_apply_mem x))
    rw [singularRadialMeasure_ball μ one_pos,ENNReal.ofReal_one]
    exact zero_lt_one
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hd).ne' hp.ne').ne' hzero

end P21481

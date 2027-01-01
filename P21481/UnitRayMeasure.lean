import P21481.LineSlopeInterval
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem unit_ray_measure (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 1)
    {x : E} (hx : x ≠ 0) :
    MeasurableSet (unitRay x) ∧ 0 < μ (unitRay x) ∧ μ (unitRay x) ≠ ∞ := by
  have hk : IsCompact (unitRay x) := isCompact_Icc.image (continuous_id.smul continuous_const)
  refine ⟨hk.measurableSet,?_,hk.measure_lt_top.ne⟩
  let S := (fun z : E => ⟪z,x⟫) ⁻¹' Ioo 0 (‖x‖^2)
  have ho : IsOpen S := isOpen_Ioo.preimage (continuous_id.inner continuous_const)
  have h : 0 < ‖x‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hn : S.Nonempty := by
    refine ⟨(1/2:ℝ) • x,?_⟩
    simp only [S,mem_preimage,mem_Ioo,real_inner_smul_left,real_inner_self_eq_norm_sq]
    constructor <;> linarith
  refine (ho.measure_pos μ hn).trans_le (measure_mono ?_)
  intro z hz
  obtain ⟨t,rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hd z
  simp only [S,mem_preimage,mem_Ioo,real_inner_smul_left,real_inner_self_eq_norm_sq] at hz
  exact ⟨t,⟨(pos_of_mul_pos_left hz.1 h.le).le,
    (mul_le_mul_iff_left₀ h).mp (by rw [one_mul]; exact hz.2.le)⟩,rfl⟩

end P21481

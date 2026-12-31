import P21481.ConeDualUnit
import P21481.WeightNondecreasingRay
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal

omit [FiniteDimensional ℝ E] in
theorem cone_weight_shift {O : Set E} (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α)
    (hw : ConcaveOn ℝ O (fun z => (w z).toReal ^ α)) (hf : ∀ z ∈ O, w z ≠ ∞)
    {p v : E} (hp : p ∈ O) (hv : v ∈ closure O) : p+v ∈ O ∧ w p ≤ w (p+v) :=
  ⟨cone_add_open ho hc hs hp hv,weight_nondecreasing_ray ha hw hf hp
    (fun t ht => cone_add_open ho hc hs hp (hs t ht v hv))⟩

omit [FiniteDimensional ℝ E] in
theorem cone_weight_contraction {O : Set E} (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α)
    (hw : ConcaveOn ℝ O (fun z => (w z).toReal ^ α)) (hf : ∀ z ∈ O, w z ≠ ∞)
    {p v : E} (hp : p ∈ O) (hv : v ∈ closure O) :
    (1/32:ℝ) • p + v ∈ O ∧
    ENNReal.ofReal ((1/64:ℝ)^α⁻¹) * w p ≤ w ((1/32:ℝ) • p + v) := by
  have hp' := cone_scale_open ho hc hs hp (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨hi,hl⟩ := cone_weight_shift ho hc hs ha hw hf hp' hv
  refine ⟨hi,le_trans ?_ hl⟩
  have h := hw.2 hp (cone_scale_open ho hc hs hp (by norm_num : (0:ℝ) < 1/63))
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num : (0:ℝ) ≤ 63/64) (by norm_num)
  rw [smul_smul,← add_smul,show (1:ℝ)/64+63/64*(1/63) = 1/32 by norm_num,
    smul_eq_mul,smul_eq_mul] at h
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf p hp))
    (hf _ hp')).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) ha).mp
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ ha.ne',Real.rpow_one]
  exact (le_add_of_nonneg_right (by positivity)).trans h

end P21481

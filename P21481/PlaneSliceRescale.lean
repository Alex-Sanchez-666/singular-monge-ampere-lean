import P21481.PlaneSliceScale
import P21481.PlaneSliceProduct
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped InnerProductSpace Pointwise

theorem plane_slice_rescale [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {V : Submodule ℝ E} {b : ℝ} (hb : 0 < b)
    (h : PlaneSliceProduct f V) : PlaneSliceProduct (b • f) V := by
  intro κ hκ
  obtain ⟨m,hm,M,hM,hs⟩ := h κ hκ
  let B := b^(Module.finrank ℝ Vᗮ)*b^2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*m/(2*b),by positivity,B*M*2/b,by positivity,?_⟩
  filter_upwards [(tendsto_id.atTop_div_const hb).eventually hs,eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*|Real.log b|))] with t ht hp hl
  change 2*|Real.log b| ≤ Real.log t at hl
  have he : Real.log t/2 ≤ Real.log (t/b) ∧ Real.log (t/b) ≤ 2*Real.log t := by
    rw [Real.log_div hp.ne' hb.ne']
    constructor <;> linarith [le_abs_self (Real.log b),neg_le_abs (Real.log b)]
  dsimp only [id] at ht ⊢
  rw [plane_slice_scale hb,scaled_section hb,diam_smul₀,Real.norm_of_nonneg hb.le,mul_pow]
  constructor
  · have hh := (mul_le_mul_of_nonneg_left he.1 (show 0 ≤ m*(t/b) by positivity)).trans ht.1
    rw [show B*m/(2*b)*t*Real.log t = B*(m*(t/b)*(Real.log t/2)) by ring]
    refine (mul_le_mul_of_nonneg_left hh hB.le).trans_eq ?_
    unfold B
    ring
  have hh := ht.2.trans (mul_le_mul_of_nonneg_left he.2 (show 0 ≤ M*(t/b) by positivity))
  calc
    _ = B*(κ.real (Vᗮ.subtype ⁻¹' sectionAt univ f (t/b))*diam (sectionAt univ f (t/b))^2) := by
      unfold B
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh hB.le).trans_eq (by ring)
end P21481

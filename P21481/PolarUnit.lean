import P21481.NormalCollapse
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

noncomputable def polarUnit (x : E) : E := ‖x‖⁻¹ • x

theorem polarUnit_norm (hx : x ≠ 0) : ‖polarUnit x‖ = 1 := by
  rw [polarUnit,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem polarUnit_scale (hr : 0 < r) (x : E) : polarUnit (r • x) = polarUnit x := by
  rw [polarUnit,norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,
    ← smul_smul,inv_smul_smul₀ hr.ne',polarUnit]

theorem polarUnit_recover (x : E) : ‖x‖ • polarUnit x = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

theorem polarUnit_continuous (hx : x ≠ 0) : ContinuousAt polarUnit x :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

theorem polarUnit_same (he : polarUnit x = polarUnit y) :
    x = (‖x‖ / ‖y‖) • y := by
  rw [div_eq_mul_inv,← smul_smul,← show polarUnit y = ‖y‖⁻¹ • y from rfl,
    ← he,polarUnit_recover]
end P21481

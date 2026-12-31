import P21481.PoleMap
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

omit [FiniteDimensional ℝ E] in
theorem rank_one_generator (Q : E →L[ℝ] E)
    (h : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1) :
    ∃ v : E, ‖Q v‖ = 1 ∧ ∀ x, ⟪Q v,Q x⟫ • Q v = Q x := by
  obtain ⟨y,hy,hh⟩ := finrank_eq_one_iff'.mp h
  obtain ⟨z,hz⟩ := y.property
  change Q z = (y:E) at hz
  have hp : 0 < ‖(y:E)‖ := norm_pos_iff.mpr (fun h => hy (Subtype.ext h))
  let v := ‖(y:E)‖⁻¹ • z
  have hv : Q v = ‖(y:E)‖⁻¹ • (y:E) := by unfold v; rw [map_smul,hz]
  have hn : ‖Q v‖ = 1 := by
    rw [hv,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  refine ⟨v,hn,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hh ⟨Q x,x,rfl⟩
  have he : Q x = (c * ‖(y:E)‖) • Q v := by
    rw [hv,smul_smul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
    exact congrArg Subtype.val hc.symm
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
end P21481

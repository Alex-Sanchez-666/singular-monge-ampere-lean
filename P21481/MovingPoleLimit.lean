import P21481.AxisNorm
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

theorem moving_pole_limit (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    {v : E} (hv : ‖Q v‖ = 1) :
    let u := fun i => ‖D i v‖⁻¹ • D i v
    (∀ i, ‖u i‖ = 1) ∧ Tendsto u atTop (𝓝 (Q v)) ∧
      Tendsto (fun i => ‖(D i).symm (u i)‖) atTop (𝓝 ‖v‖) := by
  intro u
  have ht : Tendsto (fun i => D i v) atTop (𝓝 (Q v)) :=
    ((show Continuous (fun A : E →L[ℝ] E => A v) by fun_prop).tendsto Q).comp hD
  have hi : Tendsto (fun i => ‖D i v‖⁻¹) atTop (𝓝 1) := by
    simpa only [hv,inv_one] using ht.norm.inv₀ (by rw [hv]; norm_num)
  refine ⟨?_,by simpa only [one_smul] using hi.smul ht,?_⟩
  · intro i
    have hp : 0 < ‖D i v‖ := by
      apply norm_pos_iff.mpr
      intro h
      have he := (D i).injective (h.trans (map_zero (D i)).symm)
      simp [he] at hv
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  simp only [u,map_smul,LinearEquiv.symm_apply_apply]
  simpa only [one_smul] using (hi.smul (tendsto_const_nhds (x:=v))).norm
end P21481

import P21481.RadialAnnulusQuadratic
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem axial_square_root [FiniteDimensional ℝ E] {θ : E} (hθ : ‖θ‖ = 1)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ T : E ≃ₗ[ℝ] E, ∀ v : E,
      ‖T v‖^2 = ‖v‖^2 - (1-p)*⟪θ,v⟫^2 ∧
      p*‖v‖^2 ≤ ‖T v‖^2 ∧ ‖T v‖^2 ≤ ‖v‖^2 := by
  let L : E →ₗ[ℝ] E := LinearMap.id -
    (innerSL ℝ θ).toLinearMap.smulRight ((1-Real.sqrt p) • θ)
  have he (v : E) : ‖L v‖^2 = ‖v‖^2 - (1-p)*⟪θ,v⟫^2 := by
    change ‖v - ⟪θ,v⟫ • ((1-Real.sqrt p) • θ)‖^2 = _
    rw [smul_smul,norm_sub_sq_real,norm_smul,hθ,mul_one,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right,real_inner_comm v θ]
    linear_combination ⟪v,θ⟫^2 * Real.sq_sqrt hp.le
  have hl (v : E) : p*‖v‖^2 ≤ ‖L v‖^2 := by
    have h := abs_real_inner_le_norm θ v
    rw [hθ,one_mul] at h
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hp')]
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have h := hl v
    rw [hv,norm_zero] at h
    by_contra hn
    have hpos : 0 < p*‖v‖^2 := mul_pos hp (pow_pos (norm_pos_iff.mpr hn) 2)
    linarith
  refine ⟨LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,
    fun v => ⟨he v,hl v,?_⟩⟩
  change ‖L v‖^2 ≤ _
  rw [he]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg _))

end P21481

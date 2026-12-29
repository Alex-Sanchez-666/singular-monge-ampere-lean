import P21481.ConeExpansion
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def edgeAmplitude (G : E → F) (γ : ℝ) (x : E) := (‖G x‖^2)^(-(γ/2))

theorem edgeAmplitude_smooth {G : E → F} {x : E}
    (hg : ContDiffAt ℝ ∞ G x) (hp : G x ≠ 0) (γ : ℝ) :
    ContDiffAt ℝ ∞ (edgeAmplitude G γ) x :=
  ((contDiff_norm_sq ℝ).contDiffAt.comp x hg).rpow_const_of_ne (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ F] in
theorem edgeAmplitude_positive {G : E → F} {x : E} (hp : G x ≠ 0) (γ : ℝ) :
    0 < edgeAmplitude G γ x :=
  Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.mpr hp) _) _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem edgeAmplitude_identity {G : E → F} {x : E} {u β : ℝ} {v : F}
    (hu : 0 < u) (hp : G x ≠ 0) (he : G x = u^β • v) (γ : ℝ) :
    0 < ‖v‖^2 ∧ (‖v‖^2)^(-(γ/2)) = u^(β*γ)*edgeAmplitude G γ x := by
  have hv : v ≠ 0 := by
    intro h
    exact hp (by rw [he,h,smul_zero])
  refine ⟨pow_pos (norm_pos_iff.mpr hv) _,?_⟩
  rw [edgeAmplitude,he,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hu β),
    mul_pow,Real.mul_rpow (sq_nonneg _) (sq_nonneg _),← mul_assoc,
    ← Real.rpow_natCast_mul (Real.rpow_nonneg hu.le β),
    ← Real.rpow_mul hu.le,← Real.rpow_add hu]
  norm_num
  ring_nf
  simp
end P21481

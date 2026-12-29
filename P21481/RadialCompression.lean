import P21481.CartesianDensity
import P21481.RadialBounds
open Set Metric MeasureTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A contraction by q in physical rank norm increases the radial density
by at least q^(1-d). The source set omits the singular point. -/
theorem radial_compression (S : E ≃ₗ[ℝ] E) {G : Set E} (hg : MeasurableSet G)
    (hz : (0:E) ∉ G) {q : ℝ} (hq : 0 < q) (hs : ∀ x ∈ G, ‖S x‖ ≤ q*‖x‖) :
    ENNReal.ofReal (volumeFactor S) *
      (ENNReal.ofReal (q ^ (1-(Module.finrank ℝ E : ℝ))) * singularRadialMeasure μ G) ≤
    singularRadialMeasure μ (S '' G) := by
  have he := radial_cartesian μ S.symm one_pos hg
  have him : S.symm ⁻¹' G = S '' G := by
    ext x
    obtain ⟨y,rfl⟩ := S.surjective x
    simp [S.injective.eq_iff]
  have hv : (volumeFactor S.symm)⁻¹ = volumeFactor S := by
    simp only [volumeFactor,LinearEquiv.det_coe_symm,abs_inv,inv_inv]
  rw [one_smul,him,hv,ENNReal.ofReal_one,one_mul] at he
  rw [he]
  apply mul_le_mul_of_nonneg_left _ bot_le
  let d := (Module.finrank ℝ E : ℝ)
  let C := (d * μ.real (ball (0:E) 1))⁻¹
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (C * ‖x‖ ^ (1-d))
  change ENNReal.ofReal (q ^ (1-d)) * (μ.withDensity f) G ≤
    ∫⁻ x in G, f (S x) ∂μ
  rw [withDensity_apply f hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hg
  intro x hx
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E))
  have hn : 0 < ‖S x‖ := norm_pos_iff.mpr (fun h =>
    hz ((S.injective (h.trans (map_zero S).symm)) ▸ hx))
  have hi := Real.rpow_le_rpow_of_nonpos hn (hs x hx) (sub_nonpos.mpr hd)
  rw [Real.mul_rpow hq.le (norm_nonneg _)] at hi
  unfold f
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _),mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi (by unfold C; positivity))
end P21481

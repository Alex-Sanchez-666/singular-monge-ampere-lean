import P21481.AffineDensityIntegral
import P21481.BalancedCoordinates
import P21481.SlopeImageTranslate
open MeasureTheory Set
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem balanced_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E) (S : Set E) (v : E → ℝ) (g : E → ℝ≥0∞)
    (hm : ∀ B ⊆ S, MeasurableSet B → μ (slopeImage S v B) = ∫⁻ y in B, g y ∂μ)
    (T : E ≃ₗ[ℝ] E) (x : E) :
    let F := fun z => x + T z
    let t := (volumeFactor T ^ 2) ^ ((Module.finrank ℝ E : ℝ)⁻¹)
    ∀ A ⊆ F ⁻¹' S, MeasurableSet A →
      μ (slopeImage (F ⁻¹' S) (fun z => v (F z) / t) A) = ∫⁻ z in A, g (F z) ∂μ := by
  intro F t A ha hA
  obtain ⟨ht,L,hL,hp⟩ := balanced_coordinates T hd
  have hs : F '' A ⊆ S := image_subset_iff.mpr ha
  have he : MeasurableSet (F '' A) := by
    have h : F '' A = (fun y => T.symm (y-x)) ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        simp only [mem_preimage,F,add_sub_cancel_left,T.symm_apply_apply]
        exact hz
      intro hy
      exact ⟨T.symm (y-x),hy,by simp [F,add_comm x]⟩
    rw [h]
    exact hA.preimage (T.symm.toContinuousLinearEquiv.continuous.measurable.comp
      (measurable_id.sub measurable_const))
  have h := hm _ hs he
  rw [affine_density_integral μ T x hA g,
    show F '' A = (fun z => x + z) '' (T '' A) from (image_image _ _ _).symm,
    slope_image_translate,slope_volume_transform μ T L ht hp,hL] at h
  have h0 := (ENNReal.ofReal_pos.mpr (volumeFactor_pos T)).ne'
  have hc := congrArg (fun r => (ENNReal.ofReal (volumeFactor T))⁻¹ * r) h
  simp only [← mul_assoc,ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,one_mul] at hc
  exact hc

end P21481

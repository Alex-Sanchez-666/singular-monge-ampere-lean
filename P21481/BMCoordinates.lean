import P21481.BMNormalize
open MeasureTheory Set MeasureTheory.Measure
open scoped ENNReal
namespace P21481
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (κ : Measure F) [κ.IsAddHaarMeasure]

theorem bm_min_coordinates
    (h : ∀ n : ℕ, OpenVolumeMin (volume : Measure (Fin n → ℝ))) :
    OpenVolumeMin κ := by
  let n := Module.finrank ℝ F
  let e : (Fin n → ℝ) ≃L[ℝ] F :=
    (Module.finBasis ℝ F).equivFun.symm.toContinuousLinearEquiv
  have : IsAddHaarMeasure (volume.map e) := e.isAddHaarMeasure_map _
  let c : ℝ≥0∞ := addHaarScalarFactor κ (volume.map e)
  have he : κ = c • volume.map e := isAddLeftInvariant_eq_smul _ _
  have hc : 0 < c := ENNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have hm {A : Set F} (ha : IsOpen A) (hf : κ A ≠ ∞) :
      volume (e ⁻¹' A) ≠ ∞ ∧ κ.real A = c.toReal * volume.real (e ⁻¹' A) := by
    have hk : κ A = c * volume (e ⁻¹' A) := by
      rw [he,Measure.smul_apply,smul_eq_mul,
        Measure.map_apply e.continuous.measurable ha.measurableSet]
    exact ⟨fun ht => hf (hk.trans (ENNReal.mul_eq_top.mpr (.inl ⟨hc.ne',ht⟩))),
      by rw [measureReal_def,hk,ENNReal.toReal_mul,measureReal_def]⟩
  intro U V S hu hv hs fu fv fs a b ha hb hab H
  obtain ⟨u,eu⟩ := hm hu fu
  obtain ⟨v,ev⟩ := hm hv fv
  obtain ⟨s,es⟩ := hm hs fs
  rw [eu,ev,es,← mul_min_of_nonneg _ _ ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left (h n _ _ _ (hu.preimage e.continuous)
    (hv.preimage e.continuous) (hs.preimage e.continuous) u v s a b ha hb hab ?_)
    ENNReal.toReal_nonneg
  intro x hx y hy
  rw [mem_preimage,map_add,map_smul,map_smul]
  exact H _ hx _ hy
end P21481

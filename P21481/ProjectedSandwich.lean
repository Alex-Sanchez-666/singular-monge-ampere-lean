import P21481.ProjectedMass
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
theorem projected_sandwich (T L D : E ≃ₗ[ℝ] E) {s ε : ℝ} (hs : 0 < s)
    (hDT : ∀ x, D (T x) = s • x) (ν : Measure E)
    (hν : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (1-ε) * singularRadialMeasure μ A ≤ ν A ∧
      ν A ≤ ENNReal.ofReal (1+ε) * singularRadialMeasure μ A) :
    let ρ := (ENNReal.ofReal (volumeFactor L))⁻¹ • ν.map T.symm
    let σ := ENNReal.ofReal (s / volumeFactor L) • (singularRadialMeasure μ).map D
    ENNReal.ofReal (1-ε) • σ ≤ ρ ∧ ρ ≤ ENNReal.ofReal (1+ε) • σ := by
  have aux (A : Set E) (hA : MeasurableSet A) :
      ENNReal.ofReal (1-ε) * (ENNReal.ofReal s * (singularRadialMeasure μ).map D A) ≤ ν.map T.symm A ∧
      ν.map T.symm A ≤ ENNReal.ofReal (1+ε) * (ENNReal.ofReal s * (singularRadialMeasure μ).map D A) := by
    have hm : MeasurableSet (T '' A) :=
      T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA
    have he : T.symm ⁻¹' A = T '' A := by
      ext x
      exact ⟨fun h => ⟨T.symm x,h,T.apply_symm_apply x⟩,by rintro ⟨y,hy,rfl⟩; simpa using hy⟩
    have h := hν _ hm
    rw [projected_radial_mass μ T D hs hDT hA,← he,
      ← Measure.map_apply (show Measurable T.symm from
        T.symm.toContinuousLinearEquiv.continuous.measurable) hA] at h
    exact h
  dsimp only
  constructor
  · apply Measure.le_intro
    intro A hA _
    simp only [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_div_of_pos (volumeFactor_pos L)]
    rw [div_eq_mul_inv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (aux A hA).1 (bot_le : 0 ≤ (ENNReal.ofReal (volumeFactor L))⁻¹))
    exact le_of_eq (by ac_rfl)
  · apply Measure.le_intro
    intro A hA _
    simp only [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_div_of_pos (volumeFactor_pos L)]
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (aux A hA).2 (bot_le : 0 ≤ (ENNReal.ofReal (volumeFactor L))⁻¹)).trans_eq (by ac_rfl)
end P21481

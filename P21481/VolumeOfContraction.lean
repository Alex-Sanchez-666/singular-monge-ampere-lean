import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem volume_of_contraction (κ : Measure E) [κ.IsAddHaarMeasure]
    {S T : Set E} (hf : κ S ≠ ∞) (hsub : S ⊆ T) (hp : 0 < κ.real S)
    (ht : κ T ≠ ∞) {a : ℝ} (ha : 0 < a)
    (z : E) (hc : ∀ x ∈ T, a • x + z ∈ S) :
    1 ≤ κ.real T / κ.real S ∧ κ.real T / κ.real S ≤ (a^Module.finrank ℝ E)⁻¹ := by
  refine ⟨(one_le_div hp).mpr (measureReal_mono hsub ht),?_⟩
  have hi : a • T ⊆ (fun x : E => x + z) ⁻¹' S := by
    rintro _ ⟨x,hx,rfl⟩
    exact hc x hx
  have h := measure_mono (μ:=κ) hi
  rw [measure_preimage_add_right,κ.addHaar_smul_of_nonneg ha.le] at h
  have hh := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha.le _)] at hh
  rw [div_le_iff₀ hp,le_inv_mul_iff₀ (by positivity)]
  exact hh

end P21481

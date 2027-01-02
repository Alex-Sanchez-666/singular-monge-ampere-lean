import P21481.OpenBrunnMinkowski
import Mathlib.Analysis.MeanInequalities
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (κ : Measure F) [κ.IsAddHaarMeasure]

/-- The minimum-volume form does not require nonempty input sets. -/
def OpenVolumeMin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] (ν : Measure X) : Prop :=
  ∀ U V S : Set X, IsOpen U → IsOpen V → IsOpen S →
    ν U ≠ ∞ → ν V ≠ ∞ → ν S ≠ ∞ →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (∀ x ∈ U, ∀ y ∈ V, a • x + b • y ∈ S) →
    min (ν.real U) (ν.real V) ≤ ν.real S

theorem bm_rescale (hn : 0 < Module.finrank ℝ F)
    {U : Set F} (hf : κ U ≠ ∞) {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (he : r = κ.real U ^ (Module.finrank ℝ F : ℝ)⁻¹) :
    κ ((D / r) • U) ≠ ∞ ∧ κ.real ((D / r) • U) = D ^ Module.finrank ℝ F := by
  rw [measureReal_def,κ.addHaar_smul_of_nonneg (div_pos hD hr).le]
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, ?_⟩
  have hp : r ^ Module.finrank ℝ F = κ.real U := by
    rw [he, Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne']
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), div_pow,
    ← measureReal_def, ← hp, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]

/-- Normalize the two source volumes to the power of the target radius.
The containing set and both zero-weight endpoints stay unchanged. -/
theorem bm_of_volume_min (h : OpenVolumeMin κ) : OpenBrunnMinkowski κ := by
  intro hn U V S hu hv hs u v fu fv fs a b ha hb hab H
  let r := κ.real U ^ (Module.finrank ℝ F : ℝ)⁻¹
  let s := κ.real V ^ (Module.finrank ℝ F : ℝ)⁻¹
  let D := a*r + b*s
  have hr : 0 < r := Real.rpow_pos_of_pos (ENNReal.toReal_pos (hu.measure_pos κ u).ne' fu) _
  have ht : 0 < s := Real.rpow_pos_of_pos (ENNReal.toReal_pos (hv.measure_pos κ v).ne' fv) _
  have hd : 0 < D := by
    dsimp only [D]
    rcases ha.eq_or_lt with hz|hp
    · rw [← hz, zero_mul,zero_add]
      exact mul_pos (by linarith) ht
    exact add_pos_of_pos_of_nonneg (mul_pos hp hr) (mul_nonneg hb ht.le)
  obtain ⟨hu',eu⟩ := bm_rescale κ hn fu hr hd rfl
  obtain ⟨hv',ev⟩ := bm_rescale κ hn fv ht hd rfl
  have hm := h _ _ S (hu.smul₀ (div_pos hd hr).ne') (hv.smul₀ (div_pos hd ht).ne')
    hs hu' hv' fs (a*r/D) (b*s/D) (by positivity) (by positivity)
    (by rw [← add_div, div_self hd.ne']) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [smul_smul,smul_smul,show a*r/D*(D/r) = a by field_simp,
        show b*s/D*(D/s) = b by field_simp]
      exact H x hx y hy)
  rw [eu,ev,min_self] at hm
  have hle := Real.rpow_le_rpow (pow_nonneg hd.le _) hm
    (show 0 ≤ (Module.finrank ℝ F : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast hd.le hn.ne'] at hle
end P21481

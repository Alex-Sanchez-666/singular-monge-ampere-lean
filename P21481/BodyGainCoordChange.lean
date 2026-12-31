import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem bodyGain_coord_change (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y, ⟪L y,T x⟫ = t * ⟪y,x⟫) {K A : NonemptyCompacts E}
    (hk : (A : Set E) = L ⁻¹' (K : Set E)) (x : E) :
    bodyGain K (T x) 0 = t * bodyGain A x 0 := by
  obtain ⟨y,hy,he⟩ := (bodyGain_greatest K (T x) 0).1
  obtain ⟨z,hz,hf⟩ := (bodyGain_greatest A x 0).1
  have hi : L.symm y ∈ (A : Set E) := by simpa [hk] using hy
  have hj : L z ∈ (K : Set E) := (show z ∈ L ⁻¹' (K : Set E) from hk ▸ hz)
  have h1 : ⟪L.symm y,x⟫ - 0 ≤ bodyGain A x 0 :=
    (bodyGain_greatest A x 0).2 ⟨_,hi,rfl⟩
  have h2 : ⟪L z,T x⟫ - 0 ≤ bodyGain K (T x) 0 :=
    (bodyGain_greatest K (T x) 0).2 ⟨_,hj,rfl⟩
  have h3 := hp x (L.symm y)
  rw [L.apply_symm_apply] at h3
  change ⟪y,T x⟫ - 0 = _ at he
  change ⟪z,x⟫ - 0 = _ at hf
  rw [← hf]
  rw [hp] at h2
  rw [← hf] at h1
  simp only [sub_zero] at *
  exact le_antisymm (he.symm.le.trans (h3.le.trans (mul_le_mul_of_nonneg_left h1 ht.le))) h2

end P21481

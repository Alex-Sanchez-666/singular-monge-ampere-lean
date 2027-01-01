import P21481.RotateInput
import P21481.Coordinates
import P21481.EntirePotential
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

def rotatedInputs (u : EntirePotential μ) : Set (E → ℝ) :=
  {f | ∃ R : E ≃ₗᵢ[ℝ] E, f = u.f ∘ R}

theorem rotated_input_data (u : EntirePotential μ) {ε : ℝ} (hp : u.Pinched ε)
    {f : E → ℝ} (hf : f ∈ rotatedInputs u) :
    ∃ v : EntirePotential μ, v.f = f ∧ v.Pinched ε ∧
      ∀ t > 0, μ.real (sectionAt univ f t) = μ.real (sectionAt univ u.f t) := by
  obtain ⟨R,rfl⟩ := hf
  have hpair (x y : E) : ⟪R.toLinearEquiv y,R.toLinearEquiv x⟫ = 1 * ⟪y,x⟫ := by
    rw [one_mul]
    exact R.inner_map_map y x
  have hm : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hs (A : Set E) : μ (R '' A) = μ A := by
    have h := hm.map_apply (μ:=μ) (R '' A)
    rwa [isometry_haar_map,preimage_image_eq _ R.injective] at h
  have he (A : Set E) : R.symm ⁻¹' A = R '' A := by
    ext x
    constructor
    · exact fun hx => ⟨_,hx,R.apply_symm_apply x⟩
    rintro ⟨y,hy,rfl⟩
    simpa using hy
  have hc : ConvexOn ℝ univ (u.f ∘ R) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [Function.comp_apply,map_add,map_smul]
    exact u.convex.2 (mem_univ _) (mem_univ _) ha hb hab
  have hmass (A : Set E) (hA : MeasurableSet A) :
      u.ν.map R.symm A = μ (slopeImage univ (u.f ∘ R) A) := by
    have hi : R '' slopeImage univ (u.f ∘ R) A = slopeImage univ u.f (R '' A) := by
      simpa only [preimage_univ,div_one,Function.comp_def] using!
        slopeImage_coord_change R.toLinearEquiv R.toLinearEquiv one_pos hpair univ A u.f
    rw [Measure.map_apply R.symm.continuous.measurable hA,he,
      u.mass _ (hm.measurableSet_image.mpr hA),← hi,hs]
  refine ⟨⟨u.f ∘ R,u.ν.map R.symm,hc,fun x => u.nonneg _,by simp [u.zero],hmass⟩,rfl,?_,?_⟩
  · intro A hA
    have hrad : singularRadialMeasure μ (R '' A) = singularRadialMeasure μ A := by
      have h := hm.map_apply (μ:=singularRadialMeasure μ) (R '' A)
      rwa [radial_map_of_haar_map μ R (isometry_haar_map μ R),preimage_image_eq _ R.injective] at h
    have h := hp _ (hm.measurableSet_image.mpr hA)
    rw [hrad,← he,← Measure.map_apply R.symm.continuous.measurable hA] at h
    exact h
  intro t _
  have hsec : sectionAt univ (u.f ∘ R) t = R ⁻¹' sectionAt univ u.f t := by
    simpa only [preimage_univ,div_one,one_mul,Function.comp_def] using!
      sectionAt_coord_change R.toLinearEquiv R.toLinearEquiv one_pos hpair univ u.f t
  have h := hm.map_apply (μ:=μ) (sectionAt univ u.f t)
  rw [isometry_haar_map] at h
  rw [hsec,measureReal_def,measureReal_def,h]

end P21481

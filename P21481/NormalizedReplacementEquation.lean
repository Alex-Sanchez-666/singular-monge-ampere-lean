import P21481.BalancedMass
import P21481.ModelRadialMass
import P21481.NormalizedDensityBounds
open MeasureTheory Set Metric
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem normalized_replacement_equation (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let ω := μ.real (ball (0:E) 1)
    let W := modelRadial (E := E) d ω
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ M > (0:ℝ),
    ∀ (S B : Set E) (v : E → ℝ) (L : E ≃ₗ[ℝ] E) (x : E),
      IsOpen B → S ⊆ B → (∀ y ∈ S, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
      ball (0:E) 1 ⊆ (fun y => L (y-x)) '' S →
      (∀ A ⊆ S, MeasurableSet A → μ (slopeImage S v A) = μ (slopeImage B W A)) →
      let F := fun z => x + L.symm z
      let D := (fun y => L (y-x)) '' S
      let t := (volumeFactor L.symm ^ 2) ^ ((d:ℝ)⁻¹)
      let f := fun z => ((d:ℝ)*ω)⁻¹ * ‖F z‖^(1-(d:ℝ))
      (∀ z ∈ D, a ≤ f z ∧ f z ≤ b) ∧
      (∀ z ∈ D, ∀ w ∈ D, |f z - f w| ≤ M * ‖z-w‖) ∧
      ∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D (fun z => v (F z) / t) A) = ∫⁻ z in A, ENNReal.ofReal (f z) ∂μ := by
  intro d ω W
  have hω := inv_pos.mp (ball_density_pos μ)
  obtain ⟨a,ha,b,hb,M,hM,h⟩ := normalized_density_bounds (E := E) hd hω
  refine ⟨a,ha,b,hb,M,hM,?_⟩
  intro S B v L x ho hs hr hi hm F D t f
  obtain ⟨hu,hl⟩ := h S L x hr hi
  refine ⟨hu,hl,?_⟩
  have he : D = F ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change x + L.symm (L (y-x)) ∈ S
      rwa [L.symm_apply_apply,add_comm x,sub_add_cancel]
    intro hz
    exact ⟨F z,hz,by simp [F]⟩
  rw [he]
  apply balanced_mass μ (by omega) S v
    (fun y => ENNReal.ofReal (((d:ℝ)*ω)⁻¹ * ‖y‖^(1-(d:ℝ)))) _ L.symm x
  intro A hA hme
  have hz : (0:E) ∉ A := by
    intro h0
    have hbad := (hr 0 (hA h0)).1
    norm_num at hbad
  rw [hm A hA hme]
  unfold W ω d
  rw [model_radial_mass μ (d := Module.finrank ℝ E) (by omega) rfl ho (hA.trans hs) hme hz,
    singularRadialMeasure,withDensity_apply _ hme]

end P21481

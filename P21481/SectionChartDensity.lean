import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

theorem section_chart_trace (L : E ≃ₗ[ℝ] E) (c : E) (hu : ZeroBoundaryConvex D u)
    (hh : 0 < h) :
    let T := cutChart L c
    ZeroBoundaryConvex (T '' D) (fun y => h * u (T.symm y)) := by
  intro T
  have he (w y : E) {t l : ℝ} (ht : t+l = 1) :
      t • T w + l • T y = T (t • w + l • y) := by
    change t • (L w + c) + l • (L y + c) = L (t • w + l • y) + c
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,ht,one_smul,map_add,map_smul,map_smul]
  apply ZeroBoundaryConvex.mul (v:=fun y => u (T.symm y)) _ hh.le
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨y,hy,rfl⟩ t l ht hl htl
    exact ⟨_,hu.1.1 hw hy ht hl htl,(he w y htl).symm⟩
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨y,hy,rfl⟩ t l ht hl htl
    simp only [he w y htl,T.symm_apply_apply]
    exact hu.1.2 hw hy ht hl htl
  · apply hu.2.1.comp T.symm.continuous.continuousOn
    rw [← T.image_closure]
    rintro _ ⟨w,hw,rfl⟩
    simpa using hw
  rw [← T.image_frontier]
  rintro _ ⟨w,hw,rfl⟩
  simpa using hu.2.2 w hw

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_chart_density [Nontrivial E] (L : E ≃ₗ[ℝ] E) (c : E)
    (hm : ∀ B ⊆ D, MeasurableSet B →
      μ (slopeImage D u B) = ∫⁻ w in B, ENNReal.ofReal (f w) ∂μ) :
    let T := cutChart L c
    let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
    ∀ B ⊆ T '' D, MeasurableSet B →
      μ (slopeImage (T '' D) (fun y => t * u (T.symm y)) B) =
        ∫⁻ y in B, ENNReal.ofReal (f (T.symm y)) ∂μ := by
  intro T t B hs hb
  let S := T ⁻¹' B
  have hS : MeasurableSet S := hb.preimage T.continuous.measurable
  have hd : S ⊆ D := (preimage_mono hs).trans (preimage_image_eq _ T.injective).subset
  have he : T '' S = B := image_preimage_eq B T.surjective
  have hmap : μ.map T.symm = ENNReal.ofReal (volumeFactor L) • μ := by
    ext W hW
    rw [Measure.map_apply T.symm.continuous.measurable hW,Measure.smul_apply,smul_eq_mul,
      ← T.image_eq_preimage_symm]
    exact cut_chart_volume μ L c W
  have hi := T.symm.toMeasurableEquiv.measurableEmbedding.lintegral_map (μ:=μ)
    (S.indicator (fun w => ENNReal.ofReal (f w)))
  change (∫⁻ w, S.indicator (fun y => ENNReal.ofReal (f y)) w ∂μ.map T.symm) = _ at hi
  rw [hmap,lintegral_smul_measure,smul_eq_mul,lintegral_indicator hS] at hi
  rw [← he,normalized_cut_mass μ L c D S u,hm S hd hS,hi,he,← lintegral_indicator hb]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ B <;> simp [S,indicator,hy]
end P21481

import P21481.PairedVolume
import P21481.PairedCoordinates
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Affine normalization of the source coordinates of a cut. -/
noncomputable def cutChart (L : E ≃ₗ[ℝ] E) (b : E) : E ≃ₜ E :=
  L.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)

theorem cut_chart_volume (L : E ≃ₗ[ℝ] E) (b : E) (S : Set E) :
    μ (cutChart L b '' S) = ENNReal.ofReal (volumeFactor L) * μ S := by
  have he : cutChart L b '' S = (fun x => x + -b) ⁻¹' (L '' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by change L x = L x + b + -b; simp⟩
    · rintro ⟨x,hx,h⟩
      refine ⟨x,hx,?_⟩
      change L x + b = y
      rw [h]
      simp
  rw [he,measure_preimage_add_right,scaled_slope_measure]

theorem cut_density_mass (L : E ≃ₗ[ℝ] E) (b : E) {S : Set E} (hS : MeasurableSet S)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in cutChart L b '' S, f ((cutChart L b).symm y) ∂μ) =
      ENNReal.ofReal (volumeFactor L) * ∫⁻ x in S, f x ∂μ := by
  let A := cutChart L b
  have he : μ.map A.symm = ENNReal.ofReal (volumeFactor L) • μ := by
    ext T hT
    rw [Measure.map_apply A.symm.continuous.measurable hT,Measure.smul_apply,smul_eq_mul,
      show A.symm ⁻¹' T = A '' T from (A.image_eq_preimage_symm T).symm]
    exact cut_chart_volume μ L b T
  have h := setLIntegral_map (μ := μ) hS hf A.symm.continuous.measurable
  rw [he,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    ← A.image_eq_preimage_symm] at h
  exact h.symm

/-- This identity uses slope images, with no absolute continuity assumption. -/
theorem normalized_cut_mass [Nontrivial E] (L : E ≃ₗ[ℝ] E) (b : E) (D S : Set E)
    (w : E → ℝ) :
    let A := cutChart L b
    let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
    μ (slopeImage (A '' D) (fun y => t * w (A.symm y)) (A '' S)) =
      ENNReal.ofReal (volumeFactor L) * μ (slopeImage D w S) := by
  intro A t
  have hL := volumeFactor_pos L
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨T,_,hp,_,_⟩ := paired_coordinates L ht one_pos
  have hT : volumeFactor T = volumeFactor L := by
    have h := paired_volume T L ht hp
    have hd : (Module.finrank ℝ E:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E)).ne'
    unfold t at h
    rw [← Real.rpow_mul_natCast hL.le,div_mul_cancel₀ _ hd,Real.rpow_two] at h
    apply mul_left_cancel₀ hL.ne'
    rw [h,pow_two]
  let v := fun y => t * w (A.symm y)
  have hs (x p : E) : T p ∈ slopes (A '' D) v (A x) ↔ p ∈ slopes D w x := by
    have hh (z : E) : v (A x) + ⟪T p,A z - A x⟫ ≤ v (A z) ↔
        w x + ⟪p,z-x⟫ ≤ w z := by
      have hsub : A z - A x = L (z-x) := by
        change L z + b - (L x + b) = _
        rw [map_sub,add_sub_add_right_eq_sub]
      unfold v
      rw [A.symm_apply_apply,A.symm_apply_apply,hsub,real_inner_comm,hp,
        real_inner_comm (z-x) p,← mul_add,mul_le_mul_iff_right₀ ht]
    constructor
    · exact fun h z hz => (hh z).mp (h _ ⟨z,hz,rfl⟩)
    · rintro h _ ⟨z,hz,rfl⟩
      exact (hh z).mpr (h z hz)
  have he : slopeImage (A '' D) v (A '' S) = T '' slopeImage D w S := by
    ext y
    obtain ⟨p,rfl⟩ := T.surjective y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hy⟩
      exact ⟨p,⟨x,hx,(hs x p).mp hy⟩,rfl⟩
    · rintro ⟨q,⟨x,hx,hy⟩,heq⟩
      have hh := T.injective heq
      subst q
      exact ⟨_,⟨x,hx,rfl⟩,(hs x p).mpr hy⟩
  change μ (slopeImage (A '' D) v (A '' S)) = _
  rw [he,scaled_slope_measure,hT]
end P21481

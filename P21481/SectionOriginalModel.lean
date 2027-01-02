import P21481.SectionOriginalIncrement
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_original_model {v : E → ℝ} {k m M q e : ℝ}
    (hd : Bornology.IsBounded D) (hk : 0 < k)
    (hp : SectionQuotientPair μ x D A u v k h r m M q e) :
    FrozenSectionModel μ D u k := by
  obtain ⟨L,_,_,_,_,_,_,hu,_⟩ := hp
  let T := cutChart L (-L x)
  let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
  have ht : 0 < t := by have := volumeFactor_pos L; unfold t; positivity
  have he : cutChart L.symm x = T.symm := by
    ext y
    apply T.injective
    rw [T.apply_symm_apply]
    change L (L.symm y + x) + -L x = y
    rw [map_add,L.apply_symm_apply,add_neg_cancel_right]
  have hi : T.symm '' (T '' D) = D := by
    rw [image_image]
    simp
  have ho : IsOpen D := hi ▸ T.symm.isOpenMap _ hu.1
  have hc : ZeroBoundaryConvex D u := by
    have h := section_chart_trace L.symm x hu.2.1 (inv_pos.mpr ht)
    change ZeroBoundaryConvex (cutChart L.symm x '' (T '' D))
      (fun y => t⁻¹ * (t * u (T.symm ((cutChart L.symm x).symm y)))) at h
    rw [he,hi,T.symm_symm] at h
    have hf : (fun y => t⁻¹ * (t * u (T.symm (T y)))) = u := by
      funext y
      rw [T.symm_apply_apply,inv_mul_cancel_left₀ ht.ne']
    exact hf ▸ h
  have hm (B : Set E) (hs : B ⊆ D) (hB : MeasurableSet B) :
      μ (slopeImage D u B) = ENNReal.ofReal k * μ B := by
    have h := hu.2.2.2 (T '' B) (image_mono hs)
      (T.measurableEmbedding.measurableSet_image.mpr hB)
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (volumeFactor_pos L)).ne'
      ENNReal.ofReal_ne_top).mp
    rw [← normalized_cut_mass μ L (-L x) D B u,mul_left_comm,← cut_chart_volume μ L (-L x) B]
    exact h
  refine ⟨ho,hc,section_strict_solution μ ho hd hc hk hk (f:=fun _ => k)
    (fun _ _ => ⟨le_rfl,le_rfl⟩) ?_,hm⟩
  intro B hs hB
  rw [hm B hs hB,setLIntegral_const]
end P21481

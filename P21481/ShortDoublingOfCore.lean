import P21481.SliceContractionBound
import P21481.DoublingLimitOfContractions
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem short_doubling_of_core [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hk : ∀ t > (0:ℝ), IsCompact (sectionAt univ f t))
    (hd : ∀ t > (0:ℝ), 0 < diam (sectionAt univ f t))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    (W : ℝ → Submodule ℝ E) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun t => (W t).starProjection) atTop (𝓝 V.starProjection))
    (hp : ∀ᶠ t in atTop, closedBall 0 (c * diam (sectionAt univ f t)) ⊆
      (W t).orthogonalProjectionOnto '' sectionAt univ f t)
    (hcore : ∀ δ > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ x : Vᗮ,
      closedBall ((L t).symm x) δ ⊆ L t ⁻¹' sectionAt univ f (2*t) →
      (x:E) ∈ sectionAt univ f t) :
    let S := fun t => κ.real (Vᗮ.subtype ⁻¹' sectionAt univ f t)
    Tendsto (fun t : ℝ => S (2*t) / S t) atTop (𝓝 1) := by
  intro S
  obtain ⟨A,hA,_,_,hvol⟩ := short_slice_volume μ f hn hk hd L a hf V κ W hc ht hp
  apply doubling_limit_of_contractions S (Module.finrank ℝ Vᗮ)
  intro b hb
  have hδ := mul_pos hb.1 (div_pos (half_pos hc) (show 0 < 1+c/2 by positivity))
  filter_upwards [eventually_gt_atTop 0,hvol,fixed_projection_ball f hn hk V W hc ht hp,
    hcore _ hδ] with t ht' hbound hproj hinner
  have hz : (0:E) ∈ sectionAt univ f t := by
    intro z _
    rw [inner_zero_left]
    linarith [hn z]
  have hsub := sectionAt_mono (D:=univ) (u:=f) (show t ≤ 2*t by linarith)
  obtain ⟨z,hz'⟩ := fixed_slice_inball V (L t) (sectionAt_convex _ _ _) (hk _ ht') hz
    (hf _ ht').1 (half_pos hc) hproj
  have hpos : 0 < S t := (mul_pos hA (div_pos (volumeFactor_pos (L t))
    (pow_pos (hd t ht') _))).trans_le hbound.1
  exact slice_contraction_bound V κ (L t) (sectionAt_convex _ _ _) (hk _ (by positivity : 0 < 2*t))
    (hsub hz) hsub hpos hz' hb hinner

end P21481

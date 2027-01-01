import P21481.SubpowerOfDoubling
import P21481.SectionSliceMono
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem split_subpower_volume (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 0 < k.val)
    (hs : AxisSplitting u.f L p k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ t in atTop, μ.real (sectionAt univ u.f t) ≤
      C*t^δ * diam (sectionAt univ u.f t)^k.val := by
  obtain ⟨V,_,_,h,_⟩ := short_plane μ hd u hu L a hf p k hk hs
  let κ := (Measure.addHaar : Measure Vᗮ)
  obtain ⟨⟨A,hA,_,_,hvol⟩,hl⟩ := h κ inferInstance
  let S := fun t => κ.real (Vᗮ.subtype ⁻¹' sectionAt univ u.f t)
  have hp : ∀ᶠ t in atTop, 0 < S t := by
    filter_upwards [hvol,eventually_gt_atTop 0] with t ht ht'
    exact (mul_pos hA (div_pos (volumeFactor_pos _)
      (pow_pos (u.section_diameter_positive le_rfl hu t ht') k.val))).trans_le ht.1
  obtain ⟨B,hB,hb⟩ := subpower_of_doubling (section_slice_mono Vᗮ κ u.convex) hp hl hδ
  let D := 2*(Module.finrank ℝ E:ℝ)
  have hD : 0 < D := by
    have hd' : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold D
    positivity
  let M := D^Module.finrank ℝ E * μ.real (ball (0:E) 1)
  have hM : 0 < M := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top)
  refine ⟨M*B/A,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hvol,hb] with t ht ht' hbt
  have hi := ht'.1.trans hbt
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos (u.section_diameter_positive le_rfl hu t ht) k.val)] at hi
  refine (frame_volume_bounds μ (L t) hD (hf t ht).1 (hf t ht).2).2.trans ?_
  change volumeFactor (L t) * M ≤ _
  calc
    _ = (M/A)*(A * volumeFactor (L t)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hi (div_pos hM hA).le).trans_eq (by ring)

end P21481

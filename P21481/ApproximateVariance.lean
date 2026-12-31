import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]



/-- Transfer a variance inequality through approximation. The energy only
needs a pointwise limiting majorant, with no measurable choice of Hessians. -/
theorem approximate_variance {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : ℕ → E → X → ℝ≥0∞} {f : E → X → ℝ≥0∞}
    {G : ℕ → X → ℝ≥0∞} {B H : X → ℝ≥0∞}
    (hm : ∀ n a, AEMeasurable (F n a) μ)
    (hg : ∀ n, Measurable (G n))
    (hd : ∀ n, ∀ᵐ x ∂μ, G n x ≤ H x) (hi : (∫⁻ x, H x ∂μ) ≠ ∞)
    (he : ∀ᵐ x ∂μ, ∃ b ≤ B x, Tendsto (fun n => G n x) atTop (𝓝 b))
    (hf : ∀ᵐ x ∂μ, ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (a : ℕ → E) (p : E),
      Tendsto a atTop (𝓝 p) → Tendsto (fun n => F (φ n) (a n) x) atTop (𝓝 (f p x)))
    {K : Set E} (hk : IsCompact K)
    (hl : ∀ n, ∃ a ∈ K, (∫⁻ x, F n a x ∂μ) ≤ ∫⁻ x, G n x ∂μ) :
    ∃ p : E, (∫⁻ x, f p x ∂μ) ≤ ∫⁻ x, B x ∂μ := by
  let g := fun x => liminf (fun n => G n x) atTop
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x)) ∧ g x ≤ B x := by
    filter_upwards [he] with x hx
    obtain ⟨b,hb,h⟩ := hx
    unfold g
    rw [h.liminf_eq]
    exact ⟨h,hb⟩
  have hlim := tendsto_lintegral_of_dominated_convergence H hg hd hi
    (ht.mono fun _ h => h.1)
  choose a ha hbound using hl
  obtain ⟨p,_,φ,hφ,hp⟩ := hk.tendsto_subseq ha
  have hfat := lintegral_liminf_le' (μ := μ) (u := atTop)
    (fun n => hm (φ n) (a (φ n)))
  rw [lintegral_congr_ae (hf.mono fun x hx => (hx φ hφ (fun i => a (φ i)) p hp).liminf_eq)] at hfat
  refine ⟨p,hfat.trans ?_⟩
  refine (liminf_le_liminf (Eventually.of_forall fun n => hbound (φ n))).trans ?_
  exact (hlim.comp hφ.tendsto_atTop).liminf_eq.le.trans
    (lintegral_mono_ae (ht.mono fun _ h => h.2))

end P21481

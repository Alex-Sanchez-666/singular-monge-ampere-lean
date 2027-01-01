import P21481.BoundedShortSlice
import P21481.BoundedShortProjection
import P21481.SplitShortSections
import P21481.ShortCoreRate
import P21481.TransverseAxis
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem short_plane (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 0 < k.val)
    (hs : AxisSplitting u.f L p k) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      (∀ (κ : Measure Vᗮ), κ.IsAddHaarMeasure →
        let S := fun t => κ.real (Vᗮ.subtype ⁻¹' sectionAt univ u.f t)
        let Q := fun t => volumeFactor (L t) / (diam (sectionAt univ u.f t))^k.val
        (∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, A*Q t ≤ S t ∧ S t ≤ B*Q t) ∧
        Tendsto (fun t : ℝ => S (2*t) / S t) atTop (𝓝 1)) ∧
      (2 ≤ k.val → ∃ R > (0:ℝ), ∀ t > (0:ℝ),
        Vᗮ.orthogonalProjectionOnto '' sectionAt univ u.f t ⊆ closedBall 0 R) := by
  obtain ⟨V,hV,ht,hvol⟩ := split_short_sections μ hd u hu L a hf p k hk hs
  refine ⟨V,hV,ht,hvol,?_⟩
  intro hk'
  obtain ⟨c,hc,D,_,ν,hν,he,_⟩ := hs
  have hcomp (t : ℝ) (h : 0 < t) : IsCompact (sectionAt univ u.f t) :=
    sectionAt_isCompact one_pos h.le (subset_univ _)
      ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  have hp := fixed_projection_ball u.f u.nonneg hcomp V
    (fun t => longPlane (p t).w k.val) hc ht (he.mono fun _ h => h.2.2)
  obtain ⟨α,hα,hcore⟩ := short_core_rate μ hd u hu L a hf p k hk' V (D:=D) hc hν ht
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2.1)
  obtain ⟨⟨C,hC,hdiam⟩,A,hA,haxis⟩ :=
    bounded_short_slice u.f u.nonneg hcomp L a hf p k V hV (half_pos hc) hα hp hcore
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  refine bounded_short_projection u.f u.nonneg hcomp V (fun t => longPlane (p t).w k.val)
    (half_pos hc) (mul_nonneg hA.le hB) hC ht hp ?_ hdiam
  filter_upwards [eventually_gt_atTop 0,haxis] with t ht' hlen
  intro y hy
  have hmem : (L t).symm y ∈ L t ⁻¹' sectionAt univ u.f t := by simpa using hy
  have hnorm := mem_closedBall_zero_iff.mp ((hf t ht').2 hmem)
  have h := short_component_bound (p t) k ((L t).symm y)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.trans (mul_le_mul hlen hnorm (norm_nonneg _) hA.le)

end P21481

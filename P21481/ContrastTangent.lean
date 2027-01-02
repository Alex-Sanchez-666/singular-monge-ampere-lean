import P21481.MedianTangentCompactness
import P21481.ContrastLocalMass
import P21481.ContrastPinched
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem contrast_tangent (ma : EntireAlexandrovMeasure μ)
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {V : Set E} (hv : V ∈ 𝓝 (gradient u 0))
    {b δ : ℝ} (hb' : 0 < b) (hδ : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (h : ∀ᵐ y ∂μ, y ∈ X ∩ V → 1-δ ≤ p y / b ∧ p y / b ≤ 1+δ)
    {F : Ultrafilter ℝ} (hF : (F : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ U : EntirePotential μ,
      (∀ z, Tendsto (fun s => tangentScale d s (normalized u (gradient u 0)) z)
        (F : Filter ℝ) (𝓝 (U.f z))) ∧
      (∃ L > (0:ℝ), ∀ z, U.f z ≤ L*‖z‖^(1+1/(d:ℝ))) ∧
      U.PinchedAt b⁻¹ (2*δ) := by
  obtain ⟨f,ht,hc',hn',hg,hA⟩ := median_tangent_compactness hc hlaw hx hfull hb hd he hF
  obtain ⟨ν,hν,hm⟩ := ma f hc'
  have hzero : f 0 = 0 := by
    obtain ⟨L,_,hl⟩ := hg
    have h0 := hl 0
    rw [norm_zero,Real.zero_rpow (by positivity : 1+1/(d:ℝ) ≠ 0),mul_zero] at h0
    exact le_antisymm h0 (hn' 0)
  let U : EntirePotential μ := ⟨f,ν,hc',hn',hzero,hm⟩
  have hloc : IsLocallyFiniteMeasure U.ν := hν
  refine ⟨U,ht,hg,contrast_pinched hb' hδ hd' ?_⟩
  intro A hk
  obtain ⟨hvol,M,hM⟩ := hA A hk
  change (1-δ)*b * ν.real A ≤ _ ∧ _ ≤ (1+δ)*b * ν.real A
  rw [Measure.real,hm A hk.measurableSet]
  let m := gradient u 0
  let B := fun s => slopeImage (tangentDomain d s (ball 0 1)) (tangentScale d s (normalized u m)) A
  have htr := (median_scaled_transport hc hlaw hx hfull hp hn m he hk).filter_mono hF
  have hbd := (contrast_local_mass hx hp hv hb' hd' h (isCompact_closedBall (0:E) M)).filter_mono hF
  have hi : ∀ᶠ s in (F : Filter ℝ),
      (1-δ)*b * μ.real (B s) ≤ (singularRadialMeasure μ).real A ∧
      (singularRadialMeasure μ).real A ≤ (1+δ)*b * μ.real (B s) := by
    filter_upwards [hM,htr,hbd] with s hs hs' hs''
    have hsub : B s ⊆ closedBall (0:E) M := by
      rintro y ⟨x,hx',hy⟩
      exact mem_closedBall_zero_iff.mpr ((hs x hx').2.2 y hy)
    have h1 := hs'' (B s) hsub hs'.1 hs'.2.1
    rw [← hs'.2.2]
    exact h1
  exact ⟨le_of_tendsto (hvol.const_mul _) (hi.mono fun _ h' => h'.1),
    ge_of_tendsto (hvol.const_mul _) (hi.mono fun _ h' => h'.2)⟩
end P21481

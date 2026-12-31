import P21481.ModelRadialSections
import P21481.RoundSectionRightLimit
import P21481.RoundPotentialLimit
import P21481.ScalarSectionLimits
import P21481.ScalarCoordinates
import P21481.ScalarMeasureLimit
import P21481.ScalarSectionRadius
import P21481.ProjectedScaleTransfer
import P21481.SectionFunctionalScale
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

variable [Nontrivial E]

/-- The scalar conclusion of the plateau argument once the rescaled
sections converge to balls with a common, initially unknown coefficient. -/
theorem scalar_plateau_limits (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : ℕ → E → ℝ) (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (u i) S))
    {ε t : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i)
    (hm : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S)
    {β γ : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hγ : γ = 1-β)
    (hd : 1 < Module.finrank ℝ E)
    (hc : ∀ i, ConvexOn ℝ univ (u i)) (hn : ∀ i x, 0 ≤ u i x) (h0 : ∀ i, u i 0 = 0)
    (K : ℕ → NonemptyCompacts E) (hk : ∀ i, (K i:Set E) = sectionAt univ (u i) (t i))
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i v, 0 < v → (A i v:Set E) = (t i ^ β)⁻¹ • sectionAt univ (u i) (t i*v))
    (hA : TendstoLocallyUniformlyOn A B atTop (Ioi 0))
    {r : ℝ} (hr : 0 < r) (h : ∀ v > 0, (B v:Set E) = closedBall 0 (r * v ^ β)) :
    let ω := μ.real (ball (0:E) 1)
    let U := modelRadial (E := E) (Module.finrank ℝ E) ω
    r = (((Module.finrank ℝ E:ℝ)+1) / ω) ^ β ∧
    (∀ v > 0, (B v:Set E) = sectionAt univ U v) ∧
    TendstoLocallyUniformly (fun i x => u i (t i ^ γ • x) / t i) U atTop ∧
    Tendsto (fun i => sectionFunctional μ (ν i) (u i) (K i) β γ (t i)) atTop
      (𝓝 (sectionFunctional μ (singularRadialMeasure μ) U (B 1) β γ 1)) := by
  intro ω U
  have hω : 0 < ω := ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 zero_lt_one))
    measure_ball_ne_top
  obtain ⟨heq,hlim⟩ := scalar_section_limits μ u ν hν he ht hm hβ hγ hd hc hn h0 K hk A B ha
    (fun _ hv => hA.tendsto_at hv) (round_section_right_limit B hr h) hr h
  obtain ⟨huc,hun,hu0,husec⟩ := model_radial_sections (E := E) (Nat.zero_lt_of_lt hd) hω
  have hu (v : ℝ) (hv : 0 < v) : (B v:Set E) = sectionAt univ U v := by
    unfold U
    rw [h v hv,husec v hv,heq,hβ]
  refine ⟨heq,hu,?_,?_⟩
  · obtain ⟨σ,_,_,hsec,_⟩ := scalar_view_data μ u ν hν he ht hm hβ hγ
    refine round_potential_limit (fun i => scalar_convex (hc i) _ (ht i))
      (fun i z => div_nonneg (hn i _) (ht i).le) (fun i => by simp [h0]) huc hun hu0 A B
      (fun i v hv => (ha i v hv).trans (hsec i v).symm) hu hA (Nat.zero_lt_of_lt hd) hr ?_
    simpa only [hβ] using h
  have hi : (∫⁻ v in Ioo (0:ℝ) 1, μ (B v:Set E)) =
      ∫⁻ v in Ioo (0:ℝ) 1, μ (sectionAt univ U v) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [hu v hv.1]
  rw [hi] at hlim
  exact hlim

end P21481

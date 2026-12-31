import P21481.PlateauSectionConvergence
import P21481.CompactRound
import P21481.PositiveFamily
import P21481.ProjectedPlateauRound
import P21481.RoundViewScale
import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

/-- The plateau lemma. The section family K records the original compact
sections at heights tᵢ v. Only positive heights are used. -/
theorem plateau_lemma (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (f i) S))
    (K : ℕ → ℝ → NonemptyCompacts E)
    (hK : ∀ i v, 0 < v → (K i v:Set E) = sectionAt univ (f i) (t i * v))
    {β γ : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hg : γ = 1-β)
    (hdy : ∀ n : ℤ, Tendsto (fun i =>
      sectionFunctional μ (ν i) (f i) (K i (2 ^ n)) β γ (t i * 2 ^ n) /
      sectionFunctional μ (ν i) (f i) (K i 1) β γ (t i)) atTop (𝓝 1))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hmass : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S) :
    let ω := μ.real (ball (0:E) 1)
    let q := (((Module.finrank ℝ E:ℝ)+1) / ω) ^ β
    let U := modelRadial (E := E) (Module.finrank ℝ E) ω
    TendstoLocallyUniformlyOn (fun i v => scaledBody (K i v) (t i ^ β)⁻¹)
      (fun v => compactRound E (q * v ^ β)) atTop (Ioi 0) ∧
    Tendsto (fun i => sectionFunctional μ (ν i) (f i) (K i 1) β γ (t i)) atTop
      (𝓝 (sectionFunctional μ (singularRadialMeasure μ) U (compactRound E q) β γ 1)) ∧
    TendstoLocallyUniformly (fun i x => f i (t i ^ γ • x) / t i) U atTop := by
  intro ω q U
  have hω : 0 < ω := ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 zero_lt_one))
    measure_ball_ne_top
  have hq : 0 < q := by unfold q; positivity
  let A := fun i v => scaledBody (K i v) (t i ^ β)⁻¹
  let B := fun v : ℝ => compactRound E (q * v ^ β)
  have ha (i v) (hv : 0 < v) :
      (A i v:Set E) = (t i ^ β)⁻¹ • sectionAt univ (f i) (t i*v) := by
    rw [← hK i v hv]
    exact scaledBody_coe _ _
  have hb (v : ℝ) (hv : 0 < v) : (B v:Set E) = closedBall 0 (q * v ^ β) :=
    compactRound_coe (by positivity)
  have hA := plateau_section_convergence μ alex bl bm hd f t ht hc hn h0 ν hν K hK hβ hg
    hdy he hmass A B ha hb
  have hk (i) : (K i 1:Set E) = sectionAt univ (f i) (t i) := by rw [hK _ _ one_pos,mul_one]
  obtain ⟨_,_,hu,hp⟩ := scalar_plateau_limits μ f ν hν he ht hmass hβ hg hd hc hn h0
    (fun i => K i 1) hk A B ha hA hq hb
  have h1 : B 1 = compactRound E q := by simp [B]
  rw [h1] at hp
  exact ⟨hA,hp,hu⟩

end P21481

import P21481.DyadicRoundSubsequence
import P21481.LocalLimitSubsequences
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

theorem plateau_section_convergence (μ : Measure E) [μ.IsAddHaarMeasure]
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
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i v, 0 < v → (A i v:Set E) = (t i ^ β)⁻¹ • sectionAt univ (f i) (t i*v))
    (hb : ∀ v > 0, (B v:Set E) = closedBall 0
      ((((Module.finrank ℝ E:ℝ)+1) / μ.real (ball (0:E) 1)) ^ β * v ^ β)) :
    TendstoLocallyUniformlyOn A B atTop (Ioi 0) := by
  apply local_limit_subsequences
  intro φ hφ
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((he.comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  let p := fun i => φ (i+N)
  have hp : Tendsto p atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hε (i) : ε (p i) ≤ 1/2 := (hN (i+N) (by omega)).le
  obtain ⟨ψ,r,F,g,hψ,hr,hF,hk,hrg⟩ := dyadic_round_subsequence μ alex bl bm hd
    (f ∘ p) (t ∘ p) (fun i => ht (p i)) (fun i => hc (p i)) (fun i => hn (p i))
    (fun i => h0 (p i)) (ν ∘ p) (fun i => hν (p i)) (K ∘ p) (fun i => hK (p i))
    hβ hg (fun n => (hdy n).comp hp) (ε := ε ∘ p) hε (he.comp hp) (fun i => hmass (p i))
  let q := p ∘ ψ
  have hq : Tendsto q atTop atTop := hp.comp hψ.tendsto_atTop
  have h1 (i) : (K (q i) 1:Set E) = sectionAt univ (f (q i)) (t (q i)) := by
    rw [hK _ _ one_pos,mul_one]
  have heq := (scalar_plateau_limits μ (f ∘ q) (ν ∘ q) (fun i => hν (q i))
    (ε := ε ∘ q) (t := t ∘ q) (he.comp hq) (fun i => ht (q i)) (fun i => hmass (q i))
    hβ hg hd (fun i => hc (q i)) (fun i => hn (q i)) (fun i => h0 (q i))
    (fun i => K (q i) 1) h1 F g hk hF hr hrg).1
  refine ⟨fun i => ψ i + N,?_⟩
  have hf : TendstoLocallyUniformlyOn (fun i => A (q i)) g atTop (Ioi 0) := by
    apply hF.congr
    intro i v hv
    apply NonemptyCompacts.ext
    exact (hk i v hv).trans (ha (q i) v hv).symm
  apply hf.congr_right
  intro v hv
  apply NonemptyCompacts.ext
  rw [hrg v hv,hb v hv,heq]

end P21481

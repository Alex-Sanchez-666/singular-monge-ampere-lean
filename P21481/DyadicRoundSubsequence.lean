import P21481.AffinePlateauRound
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

theorem dyadic_round_subsequence (μ : Measure E) [μ.IsAddHaarMeasure]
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
    {ε : ℕ → ℝ} (hε : ∀ i, ε i ≤ 1/2) (he : Tendsto ε atTop (𝓝 0))
    (hmass : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S) :
    ∃ (φ : ℕ → ℕ) (r : ℝ) (F : ℕ → ℝ → NonemptyCompacts E) (g : ℝ → NonemptyCompacts E),
      StrictMono φ ∧ 0 < r ∧ TendstoLocallyUniformlyOn F g atTop (Ioi 0) ∧
      (∀ i v, 0 < v → (F i v:Set E) = (t (φ i) ^ β)⁻¹ • sectionAt univ (f (φ i)) (t (φ i)*v)) ∧
      ∀ v > 0, (g v:Set E) = closedBall 0 (r * v ^ β) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L,T,D,p,hL,hpair,_,hadj,_,_,_,_,_,hσ,φ,Q,m,A,B,hφ,hQ,hnQ,hD,hm,hb,hA,hB,
    hint,ρ,hlaw,⟨α,hα⟩,hweak⟩ := affine_views μ rfl hd f t ε ht hε hc hn h0 he ν hν hmass
  let l := fun i => (p (φ i)).l 0
  have hscale (i x) : D (φ i) x = (l i)⁻¹ • L (φ i) x := by
    rw [hadj,hL]
    rfl
  let S := fun i (v : Ioi (0:ℝ)) => sectionAt univ (f (φ i)) (t (φ i) * v.val)
  have hround := affine_plateau_round μ alex bl bm hd (f ∘ φ) (t ∘ φ)
    (fun i => ht (φ i)) (fun i => hc (φ i)) (fun i => hn (φ i)) (fun i => h0 (φ i))
    (ν ∘ φ) (fun i => hν (φ i)) (K ∘ φ) (fun i => hK (φ i)) hβ hg
    (fun n => (hdy n).comp hφ.tendsto_atTop) (L ∘ φ) (T ∘ φ) (fun i => hpair (φ i))
    A B hA hB (fun v => (hint v).2) Q hQ hnQ hm hlaw hα
    (fun i => (ENNReal.ofReal (volumeFactor (L (φ i))))⁻¹ • (ν (φ i)).map (T (φ i)).symm)
    hweak (fun i s hs => (hσ (φ i) s hs).symm)
  obtain ⟨r,F,g,hr,hF,hk,hg'⟩ := round_view_scale μ (L ∘ φ) (D ∘ φ) Q hd hnQ
    (t := t ∘ φ) (l := l) (fun i => ht (φ i)) (fun i => (p (φ i)).pos 0) hscale hD hm hb
    S A B hA hB (hint _).2 hβ hround
  refine ⟨φ,r,fun i => positiveFamily (F i),positiveFamily g,hφ,hr,positiveFamily_limit hF,?_,?_⟩
  · intro i v hv
    dsimp only
    rw [positiveFamily_apply _ hv]
    exact hk i ⟨v,hv⟩
  intro v hv
  rw [positiveFamily_apply _ hv]
  exact hg' ⟨v,hv⟩

end P21481

import P21481.AffineStepObstruction
import P21481.PolarFunctional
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

theorem polar_step_obstruction (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E)
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (f i) S))
    {ε : ℕ → ℝ} (hε : ∀ i, ε i ≤ 1/2) (he : Tendsto ε atTop (𝓝 0))
    (hmass : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S)
    {δ : ℝ} (hδ : 0 < δ)
    (hbad : ∀ i, (1+δ) * polarFunctional μ (ν i) (hc i) (hn i) (t i) ≤
      polarFunctional μ (ν i) (hc i) (hn i) (t i*2)) : False := by
  let β := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  let K := fun i v => entireSection (hc i) (hn i) (t i * v)
  have hk (i v) (hv : 0 < v) : (K i v:Set E) = sectionAt univ (f i) (t i*v) :=
    entireSection_coe _ _ (mul_pos (ht i) hv)
  have hk1 (i) : K i 1 = entireSection (hc i) (hn i) (t i) := by simp [K]
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L,T,D,p,_,hpair,_,_,_,_,_,_,_,hσ,φ,Q,m,A,B,_,_,_,_,_,_,hA,hB,
    hint,ρ,_,⟨α,hα⟩,hweak⟩ := affine_views μ rfl hd f t ε ht hε hc hn h0 he ν hν hmass
  refine affine_step_obstruction μ (f ∘ φ) (t ∘ φ)
    (fun i => ht (φ i)) (fun i => hc (φ i)) (fun i => hn (φ i)) (fun i => h0 (φ i))
    (ν ∘ φ) (fun i => hν (φ i)) (K ∘ φ) (fun i => hk (φ i)) (β := β) (γ := 1-β) rfl rfl
    (L ∘ φ) (T ∘ φ) (fun i => hpair (φ i)) A B hA hB (fun v => (hint v).2) hα
    (fun i => (ENNReal.ofReal (volumeFactor (L (φ i))))⁻¹ • (ν (φ i)).map (T (φ i)).symm)
    hweak (fun i s hs => (hσ (φ i) s hs).symm) hδ ?_
  intro i
  simp only [Function.comp_apply,hk1]
  exact hbad (φ i)

end P21481

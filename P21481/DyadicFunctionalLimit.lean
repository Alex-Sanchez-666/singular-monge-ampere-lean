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

theorem dyadic_functional_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (f i) S))
    (hdy : ∀ n : ℤ, Tendsto (fun i =>
      polarFunctional μ (ν i) (hc i) (hn i) (t i * 2 ^ n) /
      polarFunctional μ (ν i) (hc i) (hn i) (t i)) atTop (𝓝 1))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hmass : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S) :
    Tendsto (fun i => polarFunctional μ (ν i) (hc i) (hn i) (t i)) atTop
      (𝓝 (radialFunctional μ)) := by
  let β := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  let K := fun i v => entireSection (hc i) (hn i) (t i * v)
  have hk (i v) (hv : 0 < v) : (K i v:Set E) = sectionAt univ (f i) (t i*v) :=
    entireSection_coe _ _ (mul_pos (ht i) hv)
  have hk1 (i) : K i 1 = entireSection (hc i) (hn i) (t i) := by simp [K]
  have hy (n : ℤ) := hdy n
  have h := plateau_lemma μ alex bl bm hd f t ht hc hn h0 ν hν K hk
    (β := β) (γ := 1-β) rfl rfl (fun n => by
      simp only [hk1]
      exact hy n) he hmass
  have hh := h.2.1
  simp only [hk1] at hh
  exact hh

end P21481

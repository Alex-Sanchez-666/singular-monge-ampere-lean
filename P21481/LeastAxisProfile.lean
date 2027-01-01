import P21481.LeastDimension
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem least_axis_profile {μ : Measure E} [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (ht : Tendsto ε atTop (𝓝 0))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (hp : ∀ i, (u i).Pinched (ε i)) {ξ : ℝ} (hx : 0 < ξ)
    (hl : ∀ i, ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ (u i).f t) ≤
      B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) :
    let U := fun i => rotatedInputs (u i)
    ∃ (s : ℕ → ℝ) (k : Fin (Module.finrank ℝ E)), (∀ i, 0 < s i) ∧ 0 < k.val ∧
      (∃ X ∈ lateFamily U s, longDimension X = k.val) ∧
      (∀ Y ∈ lateFamily U s, k.val ≤ longDimension Y) ∧
      ∀ Y ∈ lateFamily U s, longDimension Y = k.val →
        (∀ v, (Y v : Set E) = (Submodule.span ℝ (sectionDomain Y)).subtype ''
          closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹)) ∧
        ∀ B W, ProjectedMember μ Y B W → ∀ v > 0,
          μ.real (B v : Set E) / μ.real (B 1 : Set E) = v^((k.val:ℝ)/((k.val:ℝ)+1)) := by
  intro U
  obtain ⟨s,hs,_,hlo,hdata,⟨X,hX,hpos,hmin⟩,h⟩ :=
    least_dimension alex bl bm' u he ht bm hd hp hx hl
  let k : Fin (Module.finrank ℝ E) := ⟨longDimension X,hlo X hX⟩
  refine ⟨s,k,hs,hpos,⟨X,hX,rfl⟩,hmin,?_⟩
  intro Y hy hyk
  have hm (Z) (hz : Z ∈ lateFamily U s) := hyk.le.trans (hmin Z hz)
  constructor
  · obtain ⟨B,W,hw⟩ := hdata Y hy
    obtain ⟨heq,hball,_⟩ := h Y hy hm B W hw
    obtain ⟨O,_,_,_,ho,hn,_,hdom,_⟩ := hw
    rw [sectionDomain_span W W.closed_of_finiteDimensional ho hn hdom,← hyk,heq]
    exact hball
  intro B W hw
  obtain ⟨heq,_,hvol⟩ := h Y hy hm B W hw
  rw [← hyk,heq]
  exact hvol

end P21481

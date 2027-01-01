import P21481.RankOneExact
import P21481.LeastProjectedEquation
import P21481.LeastPowerLaws
import P21481.FullProjectedMember
import P21481.LateProjectedMember
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem least_dimension {μ : Measure E} [μ.IsAddHaarMeasure]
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
    ∃ s : ℕ → ℝ, (∀ i, 0 < s i) ∧ (lateFamily U s).Nonempty ∧
      (∀ C ∈ lateFamily U s, longDimension C < Module.finrank ℝ E) ∧
      (∀ Y ∈ lateFamily U s, ∃ B W, ProjectedMember μ Y B W) ∧
      (∃ X ∈ lateFamily U s, 0 < longDimension X ∧
        ∀ Y ∈ lateFamily U s, longDimension X ≤ longDimension Y) ∧
      ∀ X ∈ lateFamily U s, (∀ Y ∈ lateFamily U s, longDimension X ≤ longDimension Y) →
        ∀ B W, ProjectedMember μ X B W →
          let k := (Module.finrank ℝ W : ℝ)
          longDimension X = Module.finrank ℝ W ∧
          (∀ v, (X v : Set E) = W.subtype '' closedBall 0 ((1/2)*v.val^(k+1)⁻¹)) ∧
          ∀ v > 0, μ.real (B v : Set E) / μ.real (B 1 : Set E) = v^(k/(k+1)) := by
  intro U
  obtain ⟨s,hs,hn,hlo,hdata,hmin,h⟩ := least_projected_equation u he ht bm hd hp hx hl
  refine ⟨s,hs,hn,hlo,hdata,hmin,?_⟩
  intro X hX hm B W hw k
  obtain ⟨eq,G,c,d,hg,he',hv,hc,hc',hd₀,hd',hf,h0,hn',hz,hmass⟩ := h X hX hm B W hw
  obtain ⟨Z,hZ,hpos,hminimal⟩ := hmin
  have hdim := hpos.trans_le (hminimal X hX)
  rw [eq] at hdim
  have : Nontrivial W := Module.finrank_pos_iff.mp hdim
  refine ⟨eq,least_power_laws μ W Measure.addHaar hX (fun Y hY => eq.ge.trans (hm Y hY)) B
    ?_ G c d hg he' hv hc hc' hd₀ hd' hf h0 hn' hz hmass⟩
  intro v hv' hz' hs' hno
  rcases (show 1 ≤ Module.finrank ℝ W from hdim).eq_or_lt with h1 | h2
  · exact rank_one_exact Measure.addHaar h1.symm v hv' hz' hs'
  exact radial_of_no_loss Measure.addHaar (alex W) (bl W) (bm' W) h2 v hv' hno

end P21481

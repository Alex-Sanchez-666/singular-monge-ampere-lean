import P21481.LongDomain
import P21481.ProjectedEquation
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

def ProjectedMember [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (C : C(Ioi (0:ℝ), NonemptyCompacts E)) (B : ℝ → NonemptyCompacts E)
    (W : Submodule ℝ E) : Prop :=
  ∃ (O : Set W) (G : W → ℝ) (w : W → ℝ≥0∞) (d : ℝ≥0∞),
    let ν := (Measure.addHaar : Measure W)
    let F := openConjugate O G
    let K := fun v : ℝ => {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ O ∧ G p.1 ≤ p.2}}
    IsOpen O ∧ O.Nonempty ∧ ConvexOn ℝ O G ∧ sectionDomain C = closure (W.subtype '' O) ∧
    (∀ v, (C v : Set E) = W.subtype '' K v.val) ∧
    (∀ v > 0, μ (B v : Set E) = ∫⁻ z in O ∩ K v, w z ∂ν) ∧
    Measurable w ∧ (∀ z ∈ O, 0 < w z ∧ w z ≠ ∞) ∧
    ConcaveOn ℝ O (fun z => (w z).toReal ^ ((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ)⁻¹) ∧
    0 < d ∧ d ≠ ∞ ∧ (ν.withDensity w).map (gradient G) = d • singularRadialMeasure ν ∧
    FiniteConjugate O G ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ slopes univ F 0 = {0} ∧
    slopeImage univ F univ ⊆ closure O ∧
    ∀ S, MeasurableSet S → (∫⁻ z in slopeImage univ F S ∩ O, w z ∂ν) =
      d * singularRadialMeasure ν S

theorem ProjectedMember.domain [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {C : C(Ioi (0:ℝ), NonemptyCompacts E)} {B : ℝ → NonemptyCompacts E}
    {W : Submodule ℝ E} (h : ProjectedMember μ C B W)
    (hp : 0 < longDimension C) (hl : longDimension C < Module.finrank ℝ E) :
    LongDomain (longDimension C) (sectionDomain C) := by
  obtain ⟨O,G,w,d,ho,hn,hc,he,_,_,hm,hw,hr,hd,hd',_,hf,h0,hg,hz,hi,hs⟩ := h
  have eq : longDimension C = Module.finrank ℝ W := by
    rw [longDimension,sectionDomain_span W W.closed_of_finiteDimensional ho hn he]
  rw [eq] at hp hl ⊢
  have : Nontrivial W := Module.finrank_pos_iff.mp hp
  rw [he]
  exact longDomain_of_projected W Measure.addHaar ho hn hc hf (Nat.sub_pos_of_lt hl)
    hm hw hr hd hd' h0 hg hz hi hs

end P21481

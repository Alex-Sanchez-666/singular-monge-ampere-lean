import P21481.AlexandrovInteriorHalf
import P21481.StrictInteriorTwo
import P21481.InteriorSectionLocal
import P21481.TiltSection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)

/-- A sufficient estimate, still to be proved. The inner and outer radii
are fixed before the constant, the center, and the domain. -/
def SectionInteriorEstimate : Prop :=
  ∀ a b H s T : ℝ, 0 < a → 0 < b → 0 < H → 0 < s → 0 < T → ∃ C > (0:ℝ),
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D →
      D ⊆ ball z T → ZeroBoundaryConvex D u →
      (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ y ∈ D, ∀ w ∈ D, |f y - f w| ≤ H * Real.sqrt ‖y-w‖) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ ball z (s/2), ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ (gradient u) y‖ ≤ C) ∧
      ∀ y ∈ ball z (s/2), ∀ w ∈ ball z (s/2),
        ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) w‖ ≤ C * Real.sqrt ‖y-w‖

theorem section_to_alexandrov (h : SectionInteriorEstimate μ) :
    AlexandrovInteriorHalf μ := by
  intro a b H ha hb hH
  let d := (Module.finrank ℝ E : ℝ)
  obtain ⟨C,hC,he⟩ := h a b H 1 (d+1) ha hb hH one_pos (by unfold d; positivity)
  exact ⟨C,hC,fun D u f ho hi hout =>
    he 0 D u f ho hi (hout.trans (ball_subset_ball (by unfold d; linarith)))⟩

variable [BorelSpace E] [μ.IsAddHaarMeasure]

theorem section_to_strict (h : SectionInteriorEstimate μ) :
    StrictInteriorTwo μ := by
  intro x r _ u ρ hc hd hbounds hm z hz
  obtain ⟨a,b,ha,hb⟩ := hbounds
  have hb' := ha.trans_le ((hb z hz).1.trans (hb z hz).2)
  obtain ⟨S,p,t,s,H,ho,hs,hi,_,hout,hzero,hρ,hH,hmod,hma⟩ :=
    strict_local_section μ hz hc hd hb hm
  obtain ⟨C,_,he⟩ := h a b H s 1 ha hb' hH hs one_pos
  exact sectionTilt_restore p t
    ((he z S _ ρ ho hi hout hzero hρ hmod hma).1 z (mem_ball_self (by positivity))).1

end P21481

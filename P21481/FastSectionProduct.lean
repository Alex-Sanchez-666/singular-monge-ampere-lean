import Mathlib.Analysis.Convex.Measure
import P21481.StrictSectionClosure
import P21481.SymmetricSectionProduct
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem fast_section_product (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {u : E → ℝ} {H : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure D))
    (hz : (0:E) ∈ D) (h0 : u 0 = 0)
    (hm : ∀ x ∈ D, 0 ≤ u x ∧ u x ≤ H) (hf : ∀ z ∈ frontier D, u z = H)
    (hsym : ∀ x ∈ D, -x ∈ D ∧ u (-x) = u x)
    (he : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = singularRadialMeasure μ A)
    {h : ℝ} (hh : 0 < h) (hle : h ≤ H) :
    let M := 2*(Module.finrank ℝ E : ℝ)
    let P := ENNReal.ofReal (h^Module.finrank ℝ E)
    let K := {x ∈ closure D | u x ≤ h}
    P * (μ (closedBall (0:E) 1) * μ (closedBall (0:E) (1/(2*M)))) ≤
      μ K * singularRadialMeasure μ K ∧
    μ K * singularRadialMeasure μ K ≤
      2 * (P * (μ (closedBall (0:E) M) * μ (closedBall (0:E) 2))) := by
  intro M P K
  let S := {x ∈ D | u x < h}
  have hs : S ⊆ D := fun _ h => h.1
  have ht : IsOpen S := strict_comparison_open ho (hu.mono subset_closure)
    (show ContinuousOn (fun _ => h) D from continuousOn_const)
  have hv : Convex ℝ S := hc.convex_lt h
  have hk : closure S = K := strict_section_closure hc hu hz h0 hh (fun x hx => (hm x hx).2) hf
  have hfr (z : E) (hz : z ∈ frontier S) : h ≤ u z := by
    rw [frontier,ht.interior_eq] at hz
    by_cases hd : z ∈ D
    · exact le_of_not_gt (fun h' => hz.2 ⟨hd,h'⟩)
    rwa [hf z ⟨closure_mono hs hz.1,fun h => hd (interior_subset h)⟩]
  have hn : singularRadialMeasure μ (frontier S) = 0 :=
    (show singularRadialMeasure μ ≪ μ from withDensity_absolutelyContinuous _ _)
      (hv.addHaar_frontier μ)
  have hu' : singularRadialMeasure μ (closure S) = singularRadialMeasure μ S := by
    rw [← measure_sdiff_null hn,frontier,ht.interior_eq,sdiff_sdiff_cancel_left subset_closure]
  rw [← hk,hu']
  exact symmetric_section_product μ hc (hu.mono (closure_mono hs)) ht (hb.subset hs)
    hs hv ⟨hz,by simpa [h0] using hh⟩ h0 hh (fun x hx => (hm x hx).1)
    (fun x hx => hx.2.le) hfr
    (fun x hx => ⟨(hsym x hx.1).1,by rw [(hsym x hx.1).2]; exact hx.2⟩) he

end P21481

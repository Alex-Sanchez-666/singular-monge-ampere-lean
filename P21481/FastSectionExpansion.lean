import P21481.SymmetricDepthPacking
import P21481.FastSectionProduct
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem fast_section_expansion (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {u : E → ℝ} {H : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure D))
    (hz : (0:E) ∈ D) (h0 : u 0 = 0)
    (hm : ∀ x ∈ D, 0 ≤ u x ∧ u x ≤ H) (hf : ∀ z ∈ frontier D, u z = H)
    (hsym : ∀ x ∈ D, -x ∈ D ∧ u (-x) = u x)
    (he : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = singularRadialMeasure μ A)
    {N : ℕ} (hN : 2 < (N:ℝ) * (1/32:ℝ)^Module.finrank ℝ E)
    {h : ℝ} (hh : 0 < h) (hle : h ≤ H) {x : E} (hx : x ∈ D) (hval : u x ≤ h/2) :
    let b := 1+1/(2*(N:ℝ))
    b • x ∈ D ∧ u (b • x) < h := by
  let S := {y ∈ D | u y < h}
  let w := fun y => u y - h
  have hs : S ⊆ D := fun _ hy => hy.1
  have ht : IsOpen S := strict_comparison_open ho (hu.mono subset_closure)
    (show ContinuousOn (fun _ => h) D from continuousOn_const)
  have hv : Convex ℝ S := hc.convex_lt h
  have hw : ConvexOn ℝ D w := by
    refine ⟨hc.1,?_⟩
    intro a ha b hb' s t h1 h2 h3
    have h4 := hc.2 ha hb' h1 h2 h3
    simp only [w,smul_eq_mul] at h4 ⊢
    linarith [congrArg (fun r => r*h) h3]
  have he' (A : Set E) (ha : A ⊆ D) (hA : MeasurableSet A) :
      μ (slopeImage D w A) = singularRadialMeasure μ A := by
    have heq : slopeImage D w A = slopeImage D u A := by
      ext p
      constructor <;> rintro ⟨y,hy,hp⟩ <;> refine ⟨y,hy,?_⟩ <;> intro z hz'
      · have h' := hp z hz'
        unfold w at h'
        linarith
      unfold w
      linarith [hp z hz']
    rw [heq,he A ha hA]
  have hfr (z : E) (hz : z ∈ frontier S) : 0 ≤ w z := by
    rw [frontier,ht.interior_eq] at hz
    apply sub_nonneg.mpr
    by_cases hd : z ∈ D
    · exact le_of_not_gt (fun h' => hz.2 ⟨hd,h'⟩)
    rwa [hf z ⟨closure_mono hs hz.1,fun h => hd (interior_subset h)⟩]
  have hl (z : E) (hz : z ∈ S) : -2*(h-u x) ≤ w z ∧ w z ≤ 0 := by
    have hlt : u z < h := hz.2
    unfold w
    constructor <;> linarith [(hm z hz.1).1]
  have hn : 0 < N := by
    by_contra! h
    have : N = 0 := by omega
    norm_num [this] at hN
  have hx' : x ∈ S := ⟨hx,by linarith⟩
  have ha : -x ∈ S := ⟨(hsym x hx).1,by rw [(hsym x hx).2]; linarith⟩
  intro b
  change b • x ∈ S
  by_contra hout
  exact hN.not_ge (symmetric_depth_packing μ hw
    ((hu.mono (closure_mono hs)).sub continuousOn_const) ht hv (hb.subset hs) hs
    ⟨hz,by simpa [h0] using hh⟩ hx' ha (by linarith : 0 < h-u x)
    (by unfold w; ring) hfr hl he' hn hout)

end P21481

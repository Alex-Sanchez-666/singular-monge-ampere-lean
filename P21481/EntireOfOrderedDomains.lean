import P21481.MassOnExpandingDomains
import P21481.ConstantBoundaryExtension
import P21481.EntirePotential
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

theorem entire_of_ordered_domains (hw : BallAlexandrovStability (volume : Measure E))
    (V : Submodule ℝ E)
    (F : ℕ → E → ℝ) (D : ℕ → Set E)
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hcont : ∀ i, ContinuousOn (F i) (closure (D i))) (hn : ∀ i, ∀ x ∈ D i, 0 ≤ F i x)
    (hh : ∀ i, 0 ≤ H i) (hbd : ∀ i, ∀ x ∈ frontier (D i), F i x = H i)
    (hv : ∀ i, ConvexOn ℝ (D i) (F i)) {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hi : ∀ i, ∀ x ∈ ball (0:E) a, x ∈ D i ∧ F i x ≤ 1)
    (hc : ∀ i, ∀ h : ℝ, 0 < h → h ≤ H i → ∀ x ∈ D i, F i x ≤ h/2 →
      b • x ∈ D i ∧ F i (b • x) ≤ h)
    (hz : ∀ i, F i 0 = 0)
    {r : ℕ → ℝ} {B : ℝ} (hr : ∀ i, r i ∈ Icc 0 B)
    {e g : E} (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (hx : ∀ i, r i • e ∈ D i ∧ F i (r i • e) = 1) (hy : ∀ i, (2*r i) • g ∈ D i ∧ F i ((2*r i) • g) = 1)
    (hs : ∀ i, ∀ x ∈ V, ∀ z ∈ Vᗮ, ∀ y ∈ V, ∀ w ∈ Vᗮ, ‖x‖ = ‖y‖ → ‖z‖ = ‖w‖ →
      x+z ∈ D i → y+w ∈ D i → F i (x+z) = F i (y+w))
    (ho : ∀ i, ∀ x ∈ V, ∀ z ∈ Vᗮ, ‖x‖ = ‖z‖ → x ∈ D i → z ∈ D i → F i z ≤ F i x)
    (hm : ∀ i A, MeasurableSet A → A ⊆ interior (D i) →
      singularRadialMeasure volume A = volume (slopeImage (D i) (F i) A)) :
    ∃ u : EntirePotential (volume : Measure E), u.ν = singularRadialMeasure volume ∧
      OrderedBlocks V u.f ∧ (∃ t > (0:ℝ), u.f (t • e) = 1 ∧ u.f ((2*t) • g) = 1) ∧
      (∀ (d : ℕ) (ω : ℝ), u.f ≠ modelRadial d ω) := by
  choose G hG hpos heq hout using
    fun i => constant_boundary_extension (hcont i) (hn i) (hh i) (hbd i)
  have hvg (i : ℕ) : ConvexOn ℝ (D i) (G i) := by
    refine ⟨(hv i).1,?_⟩
    intro x h1 y h2 a b h3 h4 h5
    rw [heq i ((hv i).1 h1 h2 h3 h4 h5),heq i h1,heq i h2]
    exact (hv i).2 h1 h2 h3 h4 h5
  have hmg (i : ℕ) (A : Set E) (ha : MeasurableSet A) (hs : A ⊆ interior (D i)) :
      singularRadialMeasure volume A = volume (slopeImage (D i) (G i) A) := by
    rw [hm i A ha hs]
    congr 1
    ext p
    constructor <;> rintro ⟨x,hx,hp⟩ <;> refine ⟨x,hx,?_⟩ <;> intro z hz
    · rw [heq i (interior_subset (hs hx)),heq i hz]
      exact hp z hz
    have h := hp z hz
    rwa [heq i (interior_subset (hs hx)),heq i hz] at h
  obtain ⟨hd,φ,hφ,U,ht,hcu,hnu,hzu,hoU,hcross,hnot⟩ :=
    ordered_exhaustion_limit V G D H hH hG hpos hvg ha hb
      (fun i x h => ⟨(hi i x h).1,(heq i (hi i x h).1).le.trans (hi i x h).2⟩)
      (fun i h hp hle x hx hf => by
        rw [heq i hx] at hf
        obtain ⟨h1,h2⟩ := hc i h hp hle x hx hf
        exact ⟨h1,(heq i h1).le.trans h2⟩)
      (fun i => (heq i (hi i 0 (mem_ball_self ha)).1).trans (hz i)) hr he hg
      (fun i => (heq i (hx i).1).trans (hx i).2)
      (fun i => (heq i (hy i).1).trans (hy i).2)
      (fun i x h1 z h2 y h3 w h4 h5 h6 h7 h8 => by
        rw [heq i h7,heq i h8]; exact hs i x h1 z h2 y h3 w h4 h5 h6 h7 h8)
      (fun i x h1 z h2 h3 h4 h5 => by
        rw [heq i h4,heq i h5]; exact ho i x h1 z h2 h3 h4 h5)
  have hmass := mass_on_expanding_domains hw (D:=D ∘ φ) (F:=G ∘ φ)
    (fun i => hvg (φ i)) hcu ht (fun i => hmg (φ i))
    (fun R => hφ.tendsto_atTop.eventually (hd R))
  exact ⟨⟨U,_,hcu,hnu,hzu,hmass⟩,rfl,hoU,hcross,hnot⟩

end P21481

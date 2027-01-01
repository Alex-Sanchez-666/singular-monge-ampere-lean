import P21481.ContractingSectionsSubsequence
import P21481.NonradialAxialLimit
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem ordered_exhaustion_limit (V : Submodule ℝ E)
    (F : ℕ → E → ℝ) (D : ℕ → Set E)
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hcont : ∀ i, Continuous (F i)) (hn : ∀ i x, 0 ≤ F i x)
    (hv : ∀ i, ConvexOn ℝ (D i) (F i)) {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hi : ∀ i, ∀ x ∈ ball (0:E) a, x ∈ D i ∧ F i x ≤ 1)
    (hc : ∀ i, ∀ h : ℝ, 0 < h → h ≤ H i → ∀ x ∈ D i, F i x ≤ h/2 →
      b • x ∈ D i ∧ F i (b • x) ≤ h)
    (hz : ∀ i, F i 0 = 0)
    {r : ℕ → ℝ} {B : ℝ} (hr : ∀ i, r i ∈ Icc 0 B)
    {e g : E} (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (hx : ∀ i, F i (r i • e) = 1) (hy : ∀ i, F i ((2*r i) • g) = 1)
    (hs : ∀ i, ∀ x ∈ V, ∀ z ∈ Vᗮ, ∀ y ∈ V, ∀ w ∈ Vᗮ, ‖x‖ = ‖y‖ → ‖z‖ = ‖w‖ →
      x+z ∈ D i → y+w ∈ D i → F i (x+z) = F i (y+w))
    (ho : ∀ i, ∀ x ∈ V, ∀ z ∈ Vᗮ, ‖x‖ = ‖z‖ → x ∈ D i → z ∈ D i → F i z ≤ F i x) :
    (∀ R : ℝ, ∀ᶠ i in atTop, ball (0:E) R ⊆ D i) ∧
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ U : E → ℝ,
      TendstoLocallyUniformly (F ∘ φ) U atTop ∧ ConvexOn ℝ univ U ∧
      (∀ x, 0 ≤ U x) ∧ U 0 = 0 ∧ OrderedBlocks V U ∧
      (∃ t > (0:ℝ), U (t • e) = 1 ∧ U ((2*t) • g) = 1) ∧
      (∀ (d : ℕ) (ω : ℝ), U ≠ modelRadial d ω) := by
  obtain ⟨hd,φ,hφ,U,ht,hcU,hnU⟩ :=
    contracting_sections_subsequence F D H hH hcont hn hv ha hb hi hc
  have hl (x : E) := ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hu : U 0 = 0 :=
    tendsto_nhds_unique ((hl 0).congr (fun i => hz (φ i))) tendsto_const_nhds
  have hm (x : E) : ∀ᶠ i in atTop, x ∈ D (φ i) :=
    hφ.tendsto_atTop.eventually ((hd (‖x‖+1)).mono (fun _ h => h (by simp)))
  refine ⟨hd,φ,hφ,U,ht,hcU,hnU,hu,ordered_blocks_of_exhaustion V hl ?_ ?_,
    nonradial_of_axial_crossings hcU hu ht (r:=r ∘ φ) (fun i => hr (φ i)) he hg
      (fun i => hx (φ i)) (fun i => hy (φ i))⟩
  · intro x h1 z h2 y h3 w h4 h5 h6
    filter_upwards [hm (x+z),hm (y+w)] with i h7 h8
    exact hs (φ i) x h1 z h2 y h3 w h4 h5 h6 h7 h8
  intro x h1 z h2 h3
  filter_upwards [hm x,hm z] with i h4 h5
  exact ho (φ i) x h1 z h2 h3 h4 h5

end P21481

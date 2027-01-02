import P21481.SectionLimitOrder
import P21481.SectionDensityOrder
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_compactness_mass (ha : 0 < a) (hR : 0 < R)
    (z : E) (S : ℕ → Set E) (v f : ℕ → E → ℝ)
    (ho : ∀ i, IsOpen (S i)) (hin : ∀ i, ball z r ⊆ S i) (hout : ∀ i, S i ⊆ ball z R)
    (hu : ∀ i, ZeroBoundaryConvex (S i) (v i))
    (hf : ∀ i y, y ∈ S i → a ≤ f i y ∧ f i y ≤ b)
    (hm : ∀ i A, A ⊆ S i → MeasurableSet A →
      μ (slopeImage (S i) (v i) A) = ∫⁻ y in A, ENNReal.ofReal (f i y) ∂μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : E → ℝ, Continuous G ∧
      TendstoLocallyUniformly (fun i x => -(S (φ i)).indicator (v (φ i)) x) G atTop ∧
      IsOpen {x | 0 < G x} ∧ ball z r ⊆ {x | 0 < G x} ∧ {x | 0 < G x} ⊆ ball z R ∧
      ZeroBoundaryConvex {x | 0 < G x} (fun x => -G x) ∧
      ∀ A ⊆ {x | 0 < G x}, MeasurableSet A →
        ENNReal.ofReal a * μ A ≤ μ (slopeImage {x | 0 < G x} (fun x => -G x) A) ∧
        μ (slopeImage {x | 0 < G x} (fun x => -G x) A) ≤ ENNReal.ofReal b * μ A := by
  obtain ⟨φ,hφ,G,hG,ht,hop,hi,he,hc⟩ :=
    section_compactness μ ha hR z S v f ho hin hout hu hf hm
  refine ⟨φ,hφ,G,hG,ht,hop,hi,he,hc,?_⟩
  intro B hs hb
  have hl := section_limit_order μ (S:=S ∘ φ) (v:=v ∘ φ)
    (α:=a.toNNReal • μ) (β:=b.toNNReal • μ)
    hop hc.1 (fun i => ho (φ i)) (fun i => (hu (φ i)).1)
    (fun _ hL hk => section_limit_compact (S:=S ∘ φ) (v:=v ∘ φ) hG ht hk hL)
    (fun i A hA hA' => section_density_order μ (hf (φ i)) hA hA' (hm (φ i) A hA hA')) hs hb
  exact hl
end P21481

import P21481.SectionStrictSolution
import P21481.SectionConstantLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_strict_compactness (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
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
      StrictConvexOn ℝ {x | 0 < G x} (fun x => -G x) ∧
      (∀ c : ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ S i, |f i x - c| ≤ ε) →
        ∀ A ⊆ {x | 0 < G x}, MeasurableSet A →
          μ (slopeImage {x | 0 < G x} (fun x => -G x) A) = ENNReal.ofReal c * μ A) ∧
      ∀ A ⊆ {x | 0 < G x}, MeasurableSet A →
        ENNReal.ofReal a * μ A ≤ μ (slopeImage {x | 0 < G x} (fun x => -G x) A) ∧
        μ (slopeImage {x | 0 < G x} (fun x => -G x) A) ≤ ENNReal.ofReal b * μ A := by
  obtain ⟨φ,hφ,G,hG,ht,hop,hi,he,hc,hmass⟩ :=
    section_compactness_mass μ ha hR z S v f ho hin hout hu hf hm
  have hd := isBounded_ball.subset he
  refine ⟨φ,hφ,G,hG,ht,hop,hi,he,hc,?_,?_,hmass⟩
  · exact section_strict_negative μ hop hd hc ha hb hmass (fun x hx => neg_lt_zero.mpr hx)
  intro c hconv B hs hB
  exact section_constant_limit μ (S:=S ∘ φ) (v:=v ∘ φ) (f:=f ∘ φ) hop hd hc.1
    (fun i => ho (φ i)) (fun i => (hu (φ i)).1)
    (fun _ hL hk => section_limit_compact (S:=S ∘ φ) (v:=v ∘ φ) hG ht hk hL)
    (fun ε hε => hφ.tendsto_atTop.eventually (hconv ε hε)) (fun i => hm (φ i)) hs hB
end P21481

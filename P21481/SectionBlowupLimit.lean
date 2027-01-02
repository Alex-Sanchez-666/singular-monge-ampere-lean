import P21481.SectionStrictCompactness
import P21481.SectionFreezeDensity
import P21481.SectionCenteredNormalization
import P21481.SectionChartContraction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


def SectionConstantBlowup (D : ℕ → Set E) (v : ℕ → E → ℝ) (x : E) (c δ : ℝ) : Prop :=
  ∃ L : ℕ → E ≃ₗ[ℝ] E,
    let T := fun i => cutChart (L i) (-(L i) x)
    let S := fun i => T i '' D i
    let d := (Module.finrank ℝ E:ℝ)
    let V := fun i y => volumeFactor (L i) ^ (2/d) * v i ((T i).symm y)
    (∀ i, ball (0:E) δ ⊆ S i ∧ S i ⊆ ball 0 (2*d+1)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : E → ℝ, Continuous G ∧
      TendstoLocallyUniformly (fun i y => -(S (φ i)).indicator (V (φ i)) y) G atTop ∧
      (∀ y, G y ≤ G 0) ∧ IsOpen {y | 0 < G y} ∧
      ball (0:E) δ ⊆ {y | 0 < G y} ∧ {y | 0 < G y} ⊆ ball 0 (2*d+1) ∧
      ZeroBoundaryConvex {y | 0 < G y} (fun y => -G y) ∧
      StrictConvexOn ℝ {y | 0 < G y} (fun y => -G y) ∧
      ∀ A ⊆ {y | 0 < G y}, MeasurableSet A →
        μ (slopeImage {y | 0 < G y} (fun y => -G y) A) = ENNReal.ofReal c * μ A

theorem section_blowup_limit (ha : 0 < a) (hb : 0 < b) :
    ∃ δ > (0:ℝ), ∀ (D : ℕ → Set E) (v : ℕ → E → ℝ) (x : E) (f : E → ℝ)
      (r : ℕ → ℝ) (H : ℝ), 0 ≤ H → Tendsto r atTop (𝓝 0) →
      (∀ i, IsOpen (D i)) → (∀ i, D i ⊆ ball x (r i)) →
      (∀ i, ZeroBoundaryConvex (D i) (v i)) →
      (∀ i y, y ∈ D i → a ≤ f y ∧ f y ≤ b) →
      (∀ i A, A ⊆ D i → MeasurableSet A →
        μ (slopeImage (D i) (v i) A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ i, x ∈ D i) → (∀ i y, y ∈ D i → v i x ≤ v i y) →
      (∀ i y, y ∈ D i → |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      SectionConstantBlowup μ D v x (f x) δ := by
  obtain ⟨δ,hδ,hn⟩ := section_centered_normalization μ ha b
  refine ⟨δ,hδ,?_⟩
  intro D v x f r H hH hr ho hsub hu hf hm hx hmin hmod
  choose L hL using fun i => hn (D i) (v i) f (ho i) (isBounded_ball.subset (hsub i))
    (hu i) (hf i) (hm i) x (hx i) (hmin i)
  refine ⟨L,?_⟩
  intro T S d V
  let F := fun i y => f ((T i).symm y)
  obtain ⟨φ,hφ,G,hG,ht,hop,hi,he,hc,hstr,heq,_⟩ :=
    section_strict_compactness μ ha hb (r:=δ) (show 0 < 2*d+1 by unfold d; positivity)
      0 S V F (fun i => (hL i).1) (fun i => (hL i).2.1) (fun i => (hL i).2.2.1)
      (fun i => (hL i).2.2.2.2.2.1) (fun i => (hL i).2.2.2.2.2.2.1)
      (fun i => (hL i).2.2.2.2.2.2.2)
  have hfreeze := section_freeze_density (S:=S) (F:=F) (c:=f x) (H:=H) hr
    (fun i => section_chart_oscillation (T:=T i) hH (hsub i) (hmod i))
  refine ⟨fun i => ⟨(hL i).2.1,(hL i).2.2.1⟩,φ,hφ,G,hG,ht,?_,hop,hi,he,hc,hstr,
    heq (f x) hfreeze⟩
  exact section_minimum_limit (S:=S ∘ φ) (v:=V ∘ φ) ht
    (fun i => (hL (φ i)).2.1 (mem_ball_self hδ))
    (fun i => (hL (φ i)).2.2.2.1) (fun i => (hL (φ i)).2.2.2.2.1)
end P21481

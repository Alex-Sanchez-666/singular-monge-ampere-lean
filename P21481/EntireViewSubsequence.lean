import P21481.SymmetricNormalization
import P21481.ViewSubsequence
import P21481.ViewCoordinates
import P21481.EntireSectionJohn
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open TopologicalSpace

theorem entire_view_subsequence {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d)
    (f : ℕ → E → ℝ) (t ε : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hε : ∀ i, ε i ≤ 1/2)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (hu0 : ∀ i, f i 0 = 0)
    (hma : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ μ (slopeImage univ (f i) A) ∧
      μ (slopeImage univ (f i) A) ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A) :
    ∃ (L T D : ℕ → E ≃ₗ[ℝ] E) (p : ∀ i, PrincipalFrame (L i) d),
    let s := fun i => t i / (p i).l 0
    (∀ i, LinearMap.adjoint (L i).toLinearMap = (L i).toLinearMap) ∧
    (∀ i x y, ⟪L i y,T i x⟫ = t i * ⟪y,x⟫) ∧
    (∀ i x, D i (T i x) = s i • x) ∧
    (∀ i x, D i x = ((p i).l 0)⁻¹ • LinearMap.adjoint (L i).toLinearMap x) ∧
    (∀ i, ‖(D i).toContinuousLinearEquiv.toContinuousLinearMap‖ = 1) ∧
    (∀ i, ∃ a : E, closedBall a 1 ⊆ L i ⁻¹' sectionAt univ (f i) (t i)) ∧
    (∀ i, L i ⁻¹' sectionAt univ (f i) (t i) ⊆ closedBall (0:E) (2 * (Module.finrank ℝ E : ℝ))) ∧
    let b := fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)
    ∃ (φ : ℕ → ℕ) (Q : E →L[ℝ] E) (m : ℝ) (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
      (B : C(Ioi (0:ℝ),NonemptyCompacts E)), StrictMono φ ∧
      ‖Q‖ = 1 ∧ Tendsto (fun i => (D (φ i)).toContinuousLinearEquiv.toContinuousLinearMap)
        atTop (𝓝 Q) ∧ 0 < m ∧ Tendsto (b ∘ φ) atTop (𝓝 m) ∧
      (∀ i v, (A i v : Set E) = L (φ i) ⁻¹' sectionAt univ (f (φ i)) (t (φ i) * v.val)) ∧
      TendstoLocallyUniformly A B atTop ∧
      ∀ v, Convex ℝ (B v : Set E) ∧ (interior (B v : Set E)).Nonempty := by
  choose J a₀ hi₀ ho₀ using fun i =>
    entire_section_john μ (ht i) (hε i) (hc i) (hn i) (fun A hA => (hma i A hA).1)
  choose L a hL hi ho using fun i => symmetric_normalization (J i) (hi₀ i) (ho₀ i)
  let p := fun i => Classical.choice (principal_frame_exists (L i) hd)
  choose T D hpair hDT hadj hnorm using fun i => view_coordinates (L i) (p i) (ht i)
  have hM : 0 < 2 * (Module.finrank ℝ E : ℝ) := by have hdpos := Nat.pos_of_ne_zero (NeZero.ne d); rw [hd]; positivity
  exact ⟨L,T,D,p,hL,hpair,hDT,hadj,hnorm,(fun i => ⟨a i,hi i⟩),ho,
    view_subsequence μ f t (fun i => t i / (p i).l 0) ε L T D hM ht
      (fun i => div_pos (ht i) ((p i).pos 0)) hε hpair hDT hnorm hc hn hu0
      (fun i => ⟨a i,hi i⟩) ho hma⟩
end P21481

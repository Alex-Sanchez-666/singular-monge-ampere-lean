import P21481.SymmetricViewLimit
import P21481.ViewAngularLaw
import P21481.JointViewLimit
import P21481.ProjectedViewLaw
import P21481.EntireViewSubsequence
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


open TopologicalSpace

theorem affine_views {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d) (hd' : 1 < d)
    (f : ℕ → E → ℝ) (t ε : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hε : ∀ i, ε i ≤ 1/2)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (hu0 : ∀ i, f i 0 = 0)
    (he : Tendsto ε atTop (𝓝 0)) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A → ν i A = μ (slopeImage univ (f i) A))
    (hmass : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A) :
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
    let c := μ.real (ball (0:E) (1/2)) / (9/2)
    let M := 2 * (Module.finrank ℝ E : ℝ)
    0 < c ∧ (∀ i, c ≤ b i ∧ b i ≤ 2*(M+1)*μ.real (closedBall (0:E) M) ∧
      volumeFactor (L i) ≤ (c⁻¹ ^ d) ^ (1 / ((d+1:ℕ):ℝ)) * t i ^ ((d:ℝ) / ((d+1:ℕ):ℝ))) ∧
    let σ := fun i => (ENNReal.ofReal (volumeFactor (L i)))⁻¹ • (ν i).map (T i).symm
    (∀ i (G : Set E), MeasurableSet G →
      μ (slopeImage univ (fun z => f i (T i z) / t i) G) = σ i G) ∧
    ∃ (φ : ℕ → ℕ) (Q : E →L[ℝ] E) (m : ℝ) (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
      (B : C(Ioi (0:ℝ),NonemptyCompacts E)), StrictMono φ ∧
      LinearMap.adjoint Q.toLinearMap = Q.toLinearMap ∧
      ‖Q‖ = 1 ∧ Tendsto (fun i => (D (φ i)).toContinuousLinearEquiv.toContinuousLinearMap)
        atTop (𝓝 Q) ∧ 0 < m ∧ Tendsto (b ∘ φ) atTop (𝓝 m) ∧
      (∀ i v, (A i v : Set E) = L (φ i) ⁻¹' sectionAt univ (f (φ i)) (t (φ i) * v.val)) ∧
      TendstoLocallyUniformly A B atTop ∧
      (∀ v, Convex ℝ (B v : Set E) ∧ (interior (B v : Set E)).Nonempty) ∧
      ∃ ρ : Measure E, ProjectedViewLaw μ Q m ρ ∧
        (∃ α : Measure E, AngularRepresentation (LinearMap.range Q.toLinearMap) ρ α) ∧
        ∀ g : E → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
        Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (g x) ∂σ (φ i)) atTop
          (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂ρ)) := by
  obtain ⟨L,T,D,p,hL,hpair,hDT,hadj,hnorm,hi,ho,hc0,hv,hσ,φ,Q,m,A,B,hφ,hQ,hD,hm,hb,hA,hB,hint,
    ρ,hlaw,hweak⟩ := joint_view_limit μ hd hd' f t ε ht hε hc hn hu0 he ν hν hmass
  have hs := symmetric_view_limit L D (fun i => ((p i).l 0)⁻¹) hL hadj φ Q hD
  exact ⟨L,T,D,p,hL,hpair,hDT,hadj,hnorm,hi,ho,hc0,hv,hσ,φ,Q,m,A,B,hφ,hs,hQ,hD,hm,hb,hA,hB,hint,
    ρ,hlaw,hlaw.angular hQ hm,hweak⟩

end P21481

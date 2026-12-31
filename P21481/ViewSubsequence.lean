import P21481.ViewMassVolume
import P21481.AffineSectionSubsequence
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open TopologicalSpace

theorem view_subsequence (f : ℕ → E → ℝ) (t s ε : ℕ → ℝ) (L T D : ℕ → E ≃ₗ[ℝ] E)
    {M : ℝ} (hM : 0 < M) (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (hε : ∀ i, ε i ≤ 1/2)
    (hpair : ∀ i x y, ⟪L i y,T i x⟫ = t i * ⟪y,x⟫)
    (hDT : ∀ i x, D i (T i x) = s i • x)
    (hD : ∀ i, ‖(D i).toContinuousLinearEquiv.toContinuousLinearMap‖ = 1)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (hu0 : ∀ i, f i 0 = 0)
    (hi : ∀ i, ∃ a : E, closedBall a 1 ⊆ L i ⁻¹' sectionAt univ (f i) (t i))
    (ho : ∀ i, L i ⁻¹' sectionAt univ (f i) (t i) ⊆ closedBall (0:E) M)
    (hma : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ μ (slopeImage univ (f i) A) ∧
      μ (slopeImage univ (f i) A) ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A) :
    let b := fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)
    ∃ (φ : ℕ → ℕ) (Q : E →L[ℝ] E) (m : ℝ) (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
      (B : C(Ioi (0:ℝ),NonemptyCompacts E)), StrictMono φ ∧
      ‖Q‖ = 1 ∧ Tendsto (fun i => (D (φ i)).toContinuousLinearEquiv.toContinuousLinearMap)
        atTop (𝓝 Q) ∧ 0 < m ∧ Tendsto (b ∘ φ) atTop (𝓝 m) ∧
      (∀ i v, (A i v : Set E) = L (φ i) ⁻¹' sectionAt univ (f (φ i)) (t (φ i) * v.val)) ∧
      TendstoLocallyUniformly A B atTop ∧
      ∀ v, Convex ℝ (B v : Set E) ∧ (interior (B v : Set E)).Nonempty := by
  intro b
  let c := μ.real (ball (0:E) (1/2)) / (9/2)
  let C := 2*(M+1)*μ.real (closedBall (0:E) M)
  have hbound (i : ℕ) : 0 < c ∧ b i ∈ Icc c C := by
    obtain ⟨a,ha⟩ := hi i
    obtain ⟨h1,_,h2,h3,_⟩ := view_mass_volume μ (T i) (L i) (D i) (ht i) (hs i) hM
      (hε i) (hpair i) (hDT i) (hc i) (hn i) (hu0 i) ha (ho i) (hma i)
    exact ⟨h1,h2,h3⟩
  let F := fun i => ((D i).toContinuousLinearEquiv.toContinuousLinearMap,b i)
  have hk := (isCompact_sphere (0:E →L[ℝ] E) 1).prod (isCompact_Icc (a:=c) (b:=C))
  have hall : ∀ i, F i ∈ sphere (0:E →L[ℝ] E) 1 ×ˢ Icc c C :=
    fun i => ⟨by simp [F,hD i],(hbound i).2⟩
  obtain ⟨⟨Q,m⟩,⟨hQ,hm⟩,ψ,hψ,hlim⟩ := hk.tendsto_subseq hall
  obtain ⟨A,B,χ,_,he,hχ,hl,hB⟩ := affine_section_subsequence (f ∘ ψ) (t ∘ ψ) (L ∘ ψ)
    (fun i => ht _) (fun i => hn _) hM.le (fun i => ho _) (fun i => hi _)
  exact ⟨ψ ∘ χ,Q,m,A ∘ χ,B,hψ.comp hχ,by simpa using hQ,
    (continuous_fst.tendsto (Q,m)).comp (hlim.comp hχ.tendsto_atTop),(hbound 0).1.trans_le hm.1,(continuous_snd.tendsto (Q,m)).comp (hlim.comp hχ.tendsto_atTop),
    fun i => he (χ i),hl,fun v => ⟨(hB v).1,(hB v).2.2.1⟩⟩
end P21481

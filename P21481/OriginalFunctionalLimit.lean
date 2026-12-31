import P21481.SectionFunctionalScale
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Convergence in the original variables along a chosen sequence of affine views. -/
theorem original_functional_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    (T L : ℕ → E ≃ₗ[ℝ] E) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hp : ∀ i x y, ⟪L i y,T i x⟫ = t i * ⟪y,x⟫)
    (f : ℕ → E → ℝ) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    (hc : ∀ i, ConvexOn ℝ univ (f i))
    {C : ℝ} (hb : ∀ i, L i ⁻¹' sectionAt univ (f i) (t i) ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i w, 0 < w → (A i w : Set E) = L i ⁻¹' sectionAt univ (f i) (t i*w))
    (hA : ∀ w, 0 < w → Tendsto (fun i => A i w) atTop (𝓝 (B w)))
    {ν σ : ℕ → Measure E} {ρ α : Measure E} {W : Submodule ℝ E}
    (hs : CompactTestLimit σ ρ) (h : AngularRepresentation W ρ α)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (f i) S))
    (hσ : ∀ i S, MeasurableSet S →
      σ i S = μ (slopeImage univ (fun z => f i (T i z) / t i) S))
    (β γ : ℝ) {v : ℝ} (hv : 0 < v)
    (K : ℕ → NonemptyCompacts E)
    (hk : ∀ i, (K i : Set E) = sectionAt univ (f i) (t i*v)) :
    Tendsto (fun i => sectionFunctional μ (ν i) (f i) (K i) β γ (t i*v) /
      (volumeFactor (L i) / (t i) ^ γ)) atTop (𝓝 (limitFunctional μ α B β γ v)) := by
  let u := fun i z => f i (T i z) / t i
  have hu (i : ℕ) : ConvexOn ℝ univ (u i) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha' hb' he
    unfold u
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_div_assoc,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right ((hc i).2 (mem_univ _) (mem_univ _) ha' hb' he) (ht i).le
  have he (i : ℕ) (w : ℝ) : sectionAt univ (u i) w =
      L i ⁻¹' sectionAt univ (f i) (t i*w) := by
    simpa only [preimage_univ] using sectionAt_coord_change (T i) (L i) (ht i) (hp i) univ (f i) w
  have hn' (i : ℕ) (z : E) : 0 ≤ u i z := div_nonneg (hn i _) (ht i).le
  have h0' (i : ℕ) : u i 0 = 0 := by simp [u,h0]
  have hb' (i : ℕ) : sectionAt univ (u i) 1 ⊆ closedBall (0:E) C := by
    rw [he,mul_one]
    exact hb i
  have ha' (i : ℕ) (w : ℝ) (hw : 0 < w) := (ha i w hw).trans (he i w).symm
  apply (normalized_functional_limit μ hn' h0' hu hb' A B ha' hA hs h hσ β γ hv).congr'
  refine Eventually.of_forall fun i => Eq.symm ?_
  have he' : (A i v : Set E) = L i ⁻¹' (K i : Set E) := by rw [hk,ha i v hv]
  exact section_functional_scale μ (T i) (L i) (ht i) (hp i) he' hv (hν i) (hσ i) β γ

end P21481

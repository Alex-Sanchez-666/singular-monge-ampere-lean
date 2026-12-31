import P21481.HeightViewLimit
import P21481.PairedCoordinates
import P21481.Coordinates
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {D : Set E} {v w R : ℝ}

variable [FiniteDimensional ℝ E]

/-- The section convergence assertion of the rescaling lemma for arbitrary heights
and linear normalizations, with the same subsequence at every positive height. -/
theorem affine_section_subsequence (f : ℕ → E → ℝ) (t : ℕ → ℝ) (L : ℕ → E ≃ₗ[ℝ] E)
    (ht : ∀ i, 0 < t i) (hn : ∀ i z, 0 ≤ f i z) (hr : 0 ≤ R)
    (hb : ∀ i, L i ⁻¹' sectionAt univ (f i) (t i) ⊆ closedBall (0:E) R)
    (hi : ∀ i, ∃ a : E, closedBall a 1 ⊆ L i ⁻¹' sectionAt univ (f i) (t i)) :
    ∃ (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
      (B : C(Ioi (0:ℝ),NonemptyCompacts E)) (φ : ℕ → ℕ) (b : E),
      (∀ i v, (A i v : Set E) = L i ⁻¹' sectionAt univ (f i) (t i * v.val)) ∧
      StrictMono φ ∧ TendstoLocallyUniformly (A ∘ φ) B atTop ∧
      ∀ v : Ioi (0:ℝ), Convex ℝ (B v : Set E) ∧
        closedBall (min v.val 1 • b) (min v.val 1) ⊆ (B v : Set E) ∧
        (interior (B v : Set E)).Nonempty ∧
        (B v : Set E) ⊆ closedBall (0:E) (max 1 v.val * R) := by
  choose T _D hp _h1 _h2 using fun i => paired_coordinates (L i) (ht i) one_pos
  let g := fun i x => f i (T i x) / t i
  have hg : ∀ i z, 0 ≤ g i z := fun i z => div_nonneg (hn i _) (ht i).le
  have heq (i : ℕ) (v : ℝ) :
      sectionAt univ (g i) v = L i ⁻¹' sectionAt univ (f i) (t i * v) := by
    simpa only [preimage_univ] using
      sectionAt_coord_change (T i) (L i) (ht i) (hp i) univ (f i) v
  have hb' (i : ℕ) : sectionAt univ (g i) 1 ⊆ closedBall (0:E) R := by
    rw [heq,mul_one]
    exact hb i
  have hi' (i : ℕ) : ∃ a : E, closedBall a 1 ⊆ sectionAt univ (g i) 1 := by
    rw [heq,mul_one]
    exact hi i
  obtain ⟨B,φ,b,hφ,hl,hbdy⟩ := height_view_limit g hr hg hb' hi'
  exact ⟨fun i => heightBody (g i) (hg i) (hb' i),B,φ,b,
    fun i v => heq i v.val,hφ,hl,hbdy⟩
end P21481

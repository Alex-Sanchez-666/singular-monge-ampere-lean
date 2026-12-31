import P21481.PhysicalHomothety
import P21481.PlateauProjection
import P21481.DyadicLimitValues
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- First step of the plateau lemma, before angular rigidity.
The monotonicity and equality case are the two conclusions of height_limit. -/
theorem plateau_homothety (Q : E →L[ℝ] E)
    (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap) {a : ℝ} (ha : 0 < a)
    (B : ℝ → NonemptyCompacts E) (β : ℝ)
    (P : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (F : ℝ → ℝ)
    (hl : ∀ v > 0, Tendsto (fun i => P i v / s i) atTop (𝓝 (F v)))
    (hd : ∀ n : ℤ, Tendsto (fun i => P i (2 ^ n) / P i 1) atTop (𝓝 1))
    (hF : AntitoneOn F (Ioi 0))
    (hr : let W := LinearMap.range Q.toLinearMap
          ∀ u v : ℝ, 0 < u → u ≤ v → (∀ t ∈ Icc u v, F t = F u) →
          u ^ (-β) • (W.orthogonalProjectionOnto '' (B u:Set E)) =
          v ^ (-β) • (W.orthogonalProjectionOnto '' (B v:Set E))) :
    ∀ v > 0, F v = F 1 ∧ (bodyImage (a • Q) (B v) : Set E) =
      v ^ β • (bodyImage (a • Q) (B 1) : Set E) := by
  intro v hv
  have he := dyadic_limit_values P s F hl hd
  exact ⟨dyadic_plateau hF he hv, physical_homothety Q hs ha _ _ _
    (plateau_projection (W := LinearMap.range Q.toLinearMap) (β := β)
      (fun t => (B t : Set E)) hF he hr hv)⟩

end P21481

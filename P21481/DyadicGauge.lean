import P21481.PlateauDomain
import P21481.PlateauGauge
import P21481.PlateauProjection
import P21481.DyadicLimitValues
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace

/-- The gauge description before angular rigidity, in the surviving subspace. -/
theorem dyadic_gauge {W : Submodule ℝ E} (T : W ≃ₗ[ℝ] W)
    (B : ℝ → Set E) {β : ℝ} (hb : 0 < β)
    (P : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (F : ℝ → ℝ)
    (hl : ∀ v > 0, Tendsto (fun i => P i v / s i) atTop (𝓝 (F v)))
    (hd : ∀ n : ℤ, Tendsto (fun i => P i (2 ^ n) / P i 1) atTop (𝓝 1))
    (hF : AntitoneOn F (Ioi 0))
    (hr : ∀ u v : ℝ, 0 < u → u ≤ v → (∀ t ∈ Icc u v, F t = F u) →
          u ^ (-β) • (W.orthogonalProjectionOnto '' B u) =
          v ^ (-β) • (W.orthogonalProjectionOnto '' B v))
    {D : Set W} {G : W → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    (hne : D.Nonempty) (hf : FiniteConjugate D G) (h0 : openConjugate D G 0 = 0)
    (he : ∀ v > 0, (T ∘ W.orthogonalProjectionOnto) '' B v =
      {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}}) :
    let K := (T ∘ W.orthogonalProjectionOnto) '' B 1
    D = interior {z | ∃ r : ℝ, 0 < r ∧ z ∈ r • K} ∧
    ∀ z ∈ D, G z = gauge K z ^ β⁻¹ := by
  intro K
  have hs (v : ℝ) (hv : 0 < v) : v ^ β • K =
      {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}} := by
    rw [← he v hv]
    unfold K
    rw [Set.image_comp, Set.image_comp,
      plateau_projection B hF (dyadic_limit_values P s F hl hd) hr hv]
    change (fun x : W => v ^ β • x) '' (T '' (W.orthogonalProjectionOnto '' B 1)) =
      T '' ((fun x : W => v ^ β • x) '' (W.orthogonalProjectionOnto '' B 1))
    simp only [image_image]
    exact Set.image_congr (fun x _ => (T.map_smul (v ^ β) (W.orthogonalProjectionOnto x)).symm)
  refine ⟨plateau_domain ho hc hne hb hs, fun z hz => plateau_gauge ho hc hb hs hz ?_⟩
  have h : ⟪z,(0:W)⟫ - G z ≤ openConjugate D G 0 :=
    le_ciSup (hf 0) (⟨z,hz⟩ : D)
  simpa [h0] using h

end P21481

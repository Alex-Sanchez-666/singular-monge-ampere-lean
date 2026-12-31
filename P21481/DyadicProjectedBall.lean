import P21481.DyadicGauge
import P21481.GaugePowerLevels
import P21481.ProjectedBallOfScalar
import P21481.PhysicalLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Submodule ℝ E}

theorem dyadic_projected_ball [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    (μ : Measure W) [μ.IsAddHaarMeasure] (alex : AlexandrovExpansion μ)
    (bl : ScalarBrascampLieb μ) (T : W ≃ₗ[ℝ] W)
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
      {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (K : NonemptyCompacts W) (hK : (K:Set W) = (T ∘ W.orthogonalProjectionOnto) '' B 1)
    (hk : Convex ℝ (K:Set W)) {d : ℕ} (heβ : β = ((d:ℝ)+1)⁻¹) (hn : 1 < d)
    (hrank : Module.finrank ℝ W ≤ d)
    {w : W → ℝ≥0∞} {c : ℝ≥0∞} (hp : 0 < c) (hfin : c ≠ ∞)
    (hw : ∀ z ∉ D, w z = 0) (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hwmeas : Measurable w) (hwpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hroot : Module.finrank ℝ W < d →
      ConcaveOn ℝ D (fun x => (w x).toReal ^ ((d-Module.finrank ℝ W:ℕ):ℝ)⁻¹))
    (hconst : Module.finrank ℝ W = d → ∃ r, ∀ x ∈ D, w x = r) :
    Module.finrank ℝ W = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set W) = closedBall 0 r := by
  have H := dyadic_gauge T B hb P s F hl hd hF hr ho hc hne hf h0 he
  dsimp only at H
  rw [← hK] at H
  have hs (v : ℝ) (hv : 0 < v) : v ^ β • (K:Set W) =
      {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}} := by
    rw [← he v hv,hK]
    rw [Set.image_comp, Set.image_comp,
      plateau_projection B hF (dyadic_limit_values P s F hl hd) hr hv]
    change (fun x : W => v ^ β • x) '' (T '' (W.orthogonalProjectionOnto '' B 1)) =
      T '' ((fun x : W => v ^ β • x) '' (W.orthogonalProjectionOnto '' B 1))
    simp only [image_image]
    exact Set.image_congr (fun x _ => (T.map_smul (v ^ β) (W.orthogonalProjectionOnto x)).symm)
  obtain ⟨hg,hu⟩ := gauge_power_levels heβ H.2 hs
  exact projected_ball_of_scalar μ alex K ho hc hw hm H.1 hg hu hp hfin bl
    hwmeas hwpos hroot hconst hne hk hn hrank

end P21481

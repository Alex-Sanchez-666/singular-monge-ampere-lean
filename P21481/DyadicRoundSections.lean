import P21481.DyadicProjectedBall
import P21481.PhysicalRoundUnit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Submodule ℝ E}

theorem dyadic_round_sections [Nontrivial E] [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    (μ : Measure W) [μ.IsAddHaarMeasure] (alex : AlexandrovExpansion μ)
    (bl : ScalarBrascampLieb μ) (T : W ≃ₗ[ℝ] W)
    (B : ℝ → NonemptyCompacts E) {β : ℝ} (hb : 0 < β)
    (P : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (F : ℝ → ℝ)
    (hl : ∀ v > 0, Tendsto (fun i => P i v / s i) atTop (𝓝 (F v)))
    (hd : ∀ n : ℤ, Tendsto (fun i => P i (2 ^ n) / P i 1) atTop (𝓝 1))
    (hF : AntitoneOn F (Ioi 0))
    (hr : ∀ u v : ℝ, 0 < u → u ≤ v → (∀ t ∈ Icc u v, F t = F u) →
          u ^ (-β) • (W.orthogonalProjectionOnto '' (B u:Set E)) =
          v ^ (-β) • (W.orthogonalProjectionOnto '' (B v:Set E)))
    {D : Set W} {G : W → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    (hne : D.Nonempty) (hf : FiniteConjugate D G) (h0 : openConjugate D G 0 = 0)
    (he : ∀ v > 0, (T ∘ W.orthogonalProjectionOnto) '' (B v:Set E) =
      {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (K : NonemptyCompacts W) (hK : (K:Set W) = (T ∘ W.orthogonalProjectionOnto) '' (B 1:Set E))
    (hk : Convex ℝ (K:Set W)) {d : ℕ} (heβ : β = ((d:ℝ)+1)⁻¹) (hn : 1 < d)
    (hrank : Module.finrank ℝ W ≤ d)
    {w : W → ℝ≥0∞} {c : ℝ≥0∞} (hp : 0 < c) (hfin : c ≠ ∞)
    (hw : ∀ z ∉ D, w z = 0) (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hwmeas : Measurable w) (hwpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hroot : Module.finrank ℝ W < d →
      ConcaveOn ℝ D (fun x => (w x).toReal ^ ((d-Module.finrank ℝ W:ℕ):ℝ)⁻¹))
    (hconst : Module.finrank ℝ W = d → ∃ r, ∀ x ∈ D, w x = r)
    (Q : E →L[ℝ] E) (a : ℝ) (ht : ∀ x, (T (W.orthogonalProjectionOnto x) : E) = a • Q x)
    (hdiam : diam (bodyImage (a • Q) (B 1) : Set E) = 1) (hdim : d = Module.finrank ℝ E) :
    W = ⊤ ∧ ∀ v > 0, (bodyImage (a • Q) (B v) : Set E) = v ^ β • closedBall 0 (1/2) := by
  obtain ⟨hfull,r,_,hround⟩ := dyadic_projected_ball μ alex bl T (fun v => (B v:Set E))
    hb P s F hl hd hF hr ho hc hne hf h0 he K hK hk heβ hn hrank hp hfin hw hm
    hwmeas hwpos hroot hconst
  have hu := physical_round_unit Q a T ht (B 1) (hfull.trans hdim) (hK.symm.trans hround) hdiam
  refine ⟨Submodule.eq_top_of_finrank_eq (hfull.trans hdim),?_⟩
  intro v hv
  let L := W.subtype.comp T.toLinearMap
  have him (t : ℝ) : (bodyImage (a • Q) (B t) : Set E) =
      L '' (W.orthogonalProjectionOnto '' (B t:Set E)) := by
    rw [image_image]
    exact Set.image_congr (fun x _ => (ht x).symm)
  rw [← hu,him,him,plateau_projection (fun t => (B t:Set E)) hF
    (dyadic_limit_values P s F hl hd) hr hv]
  change L '' ((fun x : W => v ^ β • x) '' _) = (fun x : E => v ^ β • x) '' (L '' _)
  simp only [image_image,map_smul]

end P21481

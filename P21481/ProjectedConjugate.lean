import P21481.OpenConjugateOrigin
import P21481.ProjectedConjugateFinite
import P21481.ZeroSlopesSublevels
import P21481.WeightedConjugateMass
import P21481.FiberPush
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace


theorem projected_conjugate {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hB : ∀ v > 0, Convex ℝ (B v : Set E))
    (hi : ∀ v > 0, (interior (B v : Set E)).Nonempty)
    (hz : ∀ v > 0, (0:E) ∈ (B v : Set E))
    (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) {G : W → ℝ}
    (hf : ∀ y ∈ heightDomain B, limitHeight B y = G (T (W.orthogonalProjectionOnto y)))
    {C γ : ℝ} (hC : 0 < C) (hg : γ < 1) (hg0 : 0 ≤ γ)
    (hr : ∀ v : ℝ, 1 ≤ v → (B v : Set E) ⊆ closedBall 0 (C * v ^ γ))
    (ν : Measure W) [ν.IsAddHaarMeasure] {w : W → ℝ≥0∞} (hw : Measurable w)
    {d : ℝ≥0∞} (hl : (ν.withDensity w).map (gradient G) = d • singularRadialMeasure ν) :
    let P := T ∘ W.orthogonalProjectionOnto
    let O := P '' heightDomain B
    let F := openConjugate O G
    ConvexOn ℝ O G → (∀ z ∉ O, w z = 0) →
    FiniteConjugate O G ∧ ConvexOn ℝ univ F ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧
    O ⊆ slopeImage univ F univ ∧ slopeImage univ F univ ⊆ closure O ∧
    slopes univ F 0 = {z | ∀ v > 0, z ∈ P '' (B v : Set E)} ∧
    ∀ S, MeasurableSet S → ν.withDensity w (slopeImage univ F S ∩ O) =
      d * singularRadialMeasure ν S := by
  intro P O F hc hw0
  have ho := open_projection W T (heightDomain_open B)
  have hb := projected_conjugate_finite hm ht W T hf hC hg hg0 hr
  have hp : Continuous P := T.toLinearMap.continuous_of_finiteDimensional.comp
    W.orthogonalProjectionOnto.continuous
  have he (v : ℝ) (hv : 0 < v) := projected_sublevel hm hp hf hv (ht v hv) (hB v hv) (hi v hv)
  have hn : ∀ z ∈ O, 0 ≤ G z := by
    rintro _ ⟨y,hy,rfl⟩
    rw [show G (P y) = limitHeight B y from (hf y hy).symm]
    obtain ⟨t,ht',hy'⟩ := hy
    exact height_layer_floor B hm ht' (interior_subset hy') (Or.inl rfl)
  obtain ⟨y,hy⟩ := hi 1 one_pos
  have hne : O.Nonempty := ⟨P y,y,⟨1,one_pos,hy⟩,rfl⟩
  have h0 : ∀ v > 0, ((0:W),v) ∈ closure {p : W × ℝ | p.1 ∈ O ∧ G p.1 ≤ p.2} := by
    intro v hv
    have hmem : (0:W) ∈ P '' (B v : Set E) := ⟨0,hz v hv,by simp [P]⟩
    rw [he v hv] at hmem
    exact hmem
  obtain ⟨hf0,hfn⟩ := open_conjugate_origin hb hn hne h0
  obtain ⟨h₁,h₂⟩ := open_conjugate_range hb ho hc hne
  refine ⟨hb,open_conjugate_convex hb hne,hf0,hfn,h₁,h₂,?_,
    fun _ hs => weighted_conjugate_mass ν ho hc hb hw hw0 hl hs⟩
  unfold F
  rw [zero_slopes_sublevels hc hne hn hb hf0]
  ext z
  simp only [mem_ofPred_eq]
  exact forall_congr' fun v => forall_congr' fun hv => by rw [he v hv]; rfl

end P21481

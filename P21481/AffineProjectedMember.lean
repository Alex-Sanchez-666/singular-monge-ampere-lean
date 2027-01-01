import P21481.ProjectedMember
import P21481.PositiveFamily
import P21481.ProjectedPlateauRound
import P21481.RoundViewScale
import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem affine_projected_member (μ : Measure E) [μ.IsAddHaarMeasure]
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    {β γ : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hg : γ = 1-β)
    (L T : ℕ → E ≃ₗ[ℝ] E) (hp : ∀ i x y, ⟪L i y,T i x⟫ = t i * ⟪y,x⟫)
    (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E) (B : C(Ioi (0:ℝ),NonemptyCompacts E))
    (ha : ∀ i v, (A i v:Set E) = L i ⁻¹' sectionAt univ (f i) (t i*v.val))
    (hA : TendstoLocallyUniformly A B atTop)
    (hi : ∀ v, (interior (B v:Set E)).Nonempty)
    (Q : E →L[ℝ] E) (hQ : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    (hnQ : ‖Q‖ = 1) {m : ℝ} (hm : 0 < m)
    {ρ α : Measure E} (hlaw : ProjectedViewLaw μ Q m ρ)
    (hα : AngularRepresentation (LinearMap.range Q.toLinearMap) ρ α)
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S →
      σ i S = μ (slopeImage univ (fun x => f i (T i x) / t i) S))
    (a : ℝ) (ha' : 0 < a)
    (X : C(Ioi (0:ℝ), NonemptyCompacts E))
    (hx : ∀ v, X v = bodyImage (a • Q) (B v))
    (hlt : longDimension X < Module.finrank ℝ E) :
    ProjectedMember μ X (positiveFamily B) (LinearMap.range Q.toLinearMap) := by
  let u := fun i x => f i (T i x) / t i
  let F := fun i => positiveFamily (A i)
  let G := positiveFamily B
  have hu (i x) : 0 ≤ u i x := div_nonneg (hn i _) (ht i).le
  have hz (i) : u i 0 = 0 := by simp [u,h0]
  have hcu (i) : ConvexOn ℝ univ (u i) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ b c hb hc' he
    simp only [u,map_add,map_smul,smul_eq_mul]
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right ((hc i).2 (mem_univ _) (mem_univ _) hb hc' he) (ht i).le
  have hF (i v) (hv : 0 < v) : (F i v:Set E) = L i ⁻¹' sectionAt univ (f i) (t i*v) := by
    unfold F
    rw [positiveFamily_apply _ hv]
    exact ha _ _
  have hsec (i v) (hv : 0 < v) : (F i v:Set E) = sectionAt univ (u i) v := by
    rw [hF i v hv]
    simpa only [preimage_univ] using (sectionAt_coord_change (T i) (L i) (ht i) (hp i) univ (f i) v).symm
  have hlim (v) (hv : 0 < v) : Tendsto (fun i => F i v) atTop (𝓝 (G v)) :=
    (positiveFamily_limit hA).tendsto_at hv
  have hzero (i) : (0:E) ∈ (F i 1:Set E) := by
    rw [hsec i 1 one_pos]
    intro z _
    rw [inner_zero_left]
    linarith [hu i z]
  obtain ⟨C,hC⟩ := scalar_section_bound _ (hlim 1 one_pos) hzero
  have hb (i) : sectionAt univ (u i) 1 ⊆ closedBall 0 C := by
    rw [← hsec i 1 one_pos]
    exact hC i
  have hβp : 0 < β := by rw [hβ]; positivity
  have hgp : 0 ≤ γ := by rw [hg,hβ]; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  have he : (1 + 2*(Module.finrank ℝ E:ℝ))*β = 1 + γ := by
    rw [hg,hβ]
    field_simp
    ring
  have hin (v) (hv : 0 < v) : (interior (G v:Set E)).Nonempty := by
    unfold G
    rw [positiveFamily_apply _ hv]
    exact hi _
  let W := LinearMap.range Q.toLinearMap
  obtain ⟨R,g,w,d,hR,ho,hg',_,hw,hpos,_,hr,_,hk,hvol,hd,hd',hmap,hfin,_,hzero',hnon,
      hsl,_,hsub,hmass⟩ :=
    projected_equation u hu hz hb F G hsec hlim hα μ (positiveFamily_right B.continuous)
      hcu σ hs hσ hβp hg hgp he hin hlaw hQ hnQ hm Measure.addHaar Measure.addHaar ha'
  let P := R ∘ W.orthogonalProjectionOnto
  have hne : (heightDomain G).Nonempty := by
    obtain ⟨x,hx'⟩ := hin 1 one_pos
    exact ⟨x,1,one_pos,hx'⟩
  have him (S : Set E) : W.subtype '' (P '' S) = (a • Q) '' S := by
    rw [image_image]
    exact congrArg (fun f : E → E => f '' S) (funext hR)
  have hX (v : Ioi (0:ℝ)) : (X v : Set E) = (a • Q) '' (G v.val : Set E) := by
    rw [hx]
    unfold G
    rw [positiveFamily_apply _ v.property]
    rfl
  have hconv (v : ℝ) (hv : 0 < v) : Convex ℝ (G v : Set E) := by
    apply body_limit_convex (hlim v hv)
    intro i
    rw [hsec i v hv]
    exact sectionAt_convex _ _ _
  have heq := sectionDomain_projection G _ (a • Q).continuous hconv hin hX
  rw [← him] at heq
  have hdim : Module.finrank ℝ W < Module.finrank ℝ E := by
    rw [longDimension, sectionDomain_span W W.closed_of_finiteDimensional ho (hne.image P) heq] at hlt
    exact hlt
  refine ⟨P '' heightDomain G,g,w,d,ho,hne.image P,hg',heq,?_,?_,hw,hpos,
    hr hdim (bm _),hd,hd',hmap,hfin,hzero',hnon,hsl,hsub,hmass⟩
  · intro v
    rw [hX,← him]
    exact congrArg (fun S : Set W => W.subtype '' S) (hk _ v.property)
  intro v hv
  have hvv := hvol v hv
  rw [hk v hv] at hvv
  exact hvv

end P21481

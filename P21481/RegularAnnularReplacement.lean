import P21481.NormalizedAnnularReplacement
import P21481.NormalizedReplacementRegular
import P21481.SectionInnerRadius
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem regular_annular_replacement (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ A > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ (U : E → ℝ) (ε : ℝ), ConvexOn ℝ (ball x r) U → 0 ≤ ε → ε ≤ 1/2 →
    (∀ y ∈ ball x r, |U y - W y| ≤ A*r^2/8) →
    (∀ D ⊆ ball x r, MeasurableSet D →
      ENNReal.ofReal (1-ε) * μ (slopeImage (ball x r) W D) ≤ μ (slopeImage (ball x r) U D) ∧
      μ (slopeImage (ball x r) U D) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x r) W D)) →
    ∃ (S : Set E) (L : E ≃ₗ[ℝ] E) (g : E) (k : ℝ) (v : E → ℝ),
      IsOpen S ∧ closure S ⊆ ball x r ∧ ZeroBoundaryConvex S v ∧
      (∀ y ∈ S, |removePlane U g k y - v y| ≤ 4*A*ε*r^2) ∧
      (∀ D ⊆ S, MeasurableSet D → μ (slopeImage S v D) = μ (slopeImage (ball x r) W D)) ∧
      (∀ w, a*‖w‖^2 ≤ (3/4*(A*r^2))*‖L w‖^2 ∧ (3/4*(A*r^2))*‖L w‖^2 ≤ b*‖w‖^2) ∧
      ball (0:E) 1 ⊆ (fun y => L (y-x)) '' S ∧
      (fun y => L (y-x)) '' S ⊆ ball (0:E) (3/2) ∧
      (∀ y ∈ ball x (c*r), L (y-x) ∈ ball (0:E) (1/2)) ∧
      InteriorHalfEstimate (fun z => v (x + L.symm z) /
        ((volumeFactor L.symm ^ 2) ^ ((Module.finrank ℝ E : ℝ)⁻¹))) C := by
  intro W
  obtain ⟨C,hC,hreg⟩ := normalized_replacement_regular μ reg hd
  obtain ⟨a,ha,b,hb,A,hA,h⟩ := normalized_annular_replacement μ dir cmp hd
  obtain ⟨c,hc,hsmall⟩ := section_inner_radius (E := E) hb hA
  refine ⟨C,hC,c,hc,a,ha,b,hb,A,hA,?_⟩
  intro x r hr hr' U ε hu he hs hu' hm
  obtain ⟨S,L,g,k,v,ho,hi,hv,herr,hma,hl,h1,h2⟩ := h x r hr hr' U ε hu he hs hu' hm
  have hsub := subset_closure.trans hi
  exact ⟨S,L,g,k,v,ho,hi,hv,herr,hma,hl,h1,h2,
    hsmall r hr L (fun w => (hl w).2) x,
    hreg S _ v L x ho isOpen_ball hsub hv (fun y hy => hr' y (hsub hy)) h1 h2 hma⟩

end P21481

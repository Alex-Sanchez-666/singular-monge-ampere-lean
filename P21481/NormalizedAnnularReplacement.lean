import P21481.AnnularNormalization
import P21481.ModelRadialSections
import P21481.ReplaceOnSection
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem normalized_annular_replacement (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ A > (0:ℝ),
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
      (fun y => L (y-x)) '' S ⊆ ball (0:E) (3/2) := by
  intro W
  have hω : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hw : ConvexOn ℝ univ W :=
    (model_radial_sections (E := E) (Nat.zero_lt_of_lt hd) hω).1
  obtain ⟨a,ha,b,hb,A,hA,h⟩ := annular_normalization (E := E) (Nat.zero_lt_of_lt hd) hω
  refine ⟨a,ha,b,hb,A,hA,?_⟩
  intro x r hr hx U ε hc he he' hu hm
  obtain ⟨s,⟨hs,hs'⟩,g,k,hcl,hl,L,hL,hi,ho⟩ := h x r hr hx U hu
  let S := {y ∈ ball x s | removePlane U g k y < 0}
  have hsub : closure S ⊆ ball x s := hcl.trans (closedBall_subset_ball (half_lt_self hs))
  have hsr : ball x s ⊆ ball x r := ball_subset_ball hs'
  have hcv := hc.subset hsr (convex_ball _ _)
  have hop : IsOpen S := (replacement_domain isOpen_ball (remove_plane_convex hcv g k) hsub).1
  have hn : S.Nonempty := by
    obtain ⟨y,hy,_⟩ := hi (mem_ball_self one_pos)
    exact ⟨y,hy⟩
  have hbd : Bornology.IsBounded S := isBounded_ball.subset (subset_closure.trans hsub)
  have hw' := hw.subset (subset_univ (ball x r)) (convex_ball _ _)
  obtain ⟨v,hv,hv',herr⟩ := replace_on_section μ dir cmp isOpen_ball hcv
    (hw'.subset hsr (convex_ball _ _)) he he' (fun D hD hme => by
      rw [slopeImage_restrict hc hsr (by rw [isOpen_ball.interior_eq]; exact hD),
        slopeImage_restrict hw' hsr (by rw [isOpen_ball.interior_eq]; exact hD)]
      exact hm D (hD.trans hsr) hme) g k (S := S) rfl hsub hbd hn
      (by positivity : 0 ≤ 2*(A*r^2)) hl
  refine ⟨S,L,g,k,v,hop,hsub.trans hsr,hv,fun y hy => (herr y hy).trans_eq (by ring),
    ?_,hL,hi,ho⟩
  intro D hD hme
  rw [hv' D hD hme]
  exact congrArg μ (slopeImage_restrict hw' hsr (by
    rw [isOpen_ball.interior_eq]
    exact hD.trans (subset_closure.trans hsub)))

end P21481

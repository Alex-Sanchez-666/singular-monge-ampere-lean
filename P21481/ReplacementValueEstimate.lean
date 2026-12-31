import P21481.LocalDirichletReplacement
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem replacement_value_estimate (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c > (0:ℝ), ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (U W : E → ℝ) (m n : E) (z w : ℝ)
      (δ ε : ℝ), δ ≤ a/16*r^2 → 0 ≤ ε → ε ≤ 1/2 →
      ConvexOn ℝ (ball x₀ r) U → ConvexOn ℝ (ball x₀ r) W →
      (∀ x ∈ ball x₀ r, a*dist x x₀^2 ≤ removePlane W m z x ∧
        removePlane W m z x ≤ b*dist x x₀^2) →
      (∀ x ∈ ball x₀ r, |removePlane U n w x - W x| ≤ δ) →
      (∀ A ⊆ ball x₀ r, MeasurableSet A →
        ENNReal.ofReal (1-ε) * μ (slopeImage (ball x₀ r) W A) ≤ μ (slopeImage (ball x₀ r) U A) ∧
        μ (slopeImage (ball x₀ r) U A) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x₀ r) W A)) →
      ∃ V : E → ℝ, ConvexOn ℝ (ball x₀ (c*r)) V ∧
        (∀ A ⊆ ball x₀ (c*r), MeasurableSet A →
          μ (slopeImage (ball x₀ (c*r)) V A) = μ (slopeImage (ball x₀ r) W A)) ∧
        ∀ x ∈ ball x₀ (c*r), |removePlane U n w x - V x| ≤ a/2*ε*r^2 ∧
          |V x - W x| ≤ δ + a/2*ε*r^2 := by
  obtain ⟨c,hc,h⟩ := local_dirichlet_replacement μ dir cmp ha hb
  refine ⟨c,hc,?_⟩
  intro x₀ r hr U W m n z w δ ε hd he hs hu hw hq hclose hm
  let k := z+a/8*r^2
  obtain ⟨hi,ho,v,hv,hv',herr⟩ := h x₀ r hr (removePlane U n w) W m z δ ε hd he hs
    (remove_plane_convex hu n w) hw hq hclose (fun A hA hme => by
      rw [remove_plane_mass]
      exact hm A hA hme)
  let V := removePlane v (-m) (-k)
  have hcv := remove_plane_convex hv.1 (-m) (-k)
  refine ⟨V,hcv.subset hi (convex_ball _ _),?_,?_⟩
  · intro A hA hme
    unfold V
    rw [slopeImage_restrict hcv hi (by rw [isOpen_ball.interior_eq]; exact hA),remove_plane_mass]
    exact hv' A (hA.trans hi) hme
  · intro x hx
    have h1 : |removePlane U n w x - V x| ≤ a/2*ε*r^2 := by
      have heq : removePlane U n w x - V x =
          removePlane (removePlane U n w) m k x - v x := by
        simp only [V,removePlane,inner_neg_left]
        ring
      rw [heq]
      exact herr x (hi hx)
    have hx' : x ∈ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
      (ho (subset_closure (hi hx)))
    have h2 := abs_le.mp (hclose x hx')
    refine ⟨h1,abs_le.mpr ?_⟩
    obtain ⟨hl,hh⟩ := abs_le.mp h1
    constructor <;> linarith [h2.1,h2.2]

end P21481

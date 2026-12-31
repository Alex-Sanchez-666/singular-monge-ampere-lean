import P21481.TiltedSection
import P21481.ReplaceOnSection
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem local_dirichlet_replacement (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c > (0:ℝ), ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (U W : E → ℝ) (m : E) (z : ℝ)
      (δ ε : ℝ), δ ≤ a/16*r^2 → 0 ≤ ε → ε ≤ 1/2 →
      ConvexOn ℝ (ball x₀ r) U → ConvexOn ℝ (ball x₀ r) W →
      (∀ x ∈ ball x₀ r, a*dist x x₀^2 ≤ removePlane W m z x ∧
        removePlane W m z x ≤ b*dist x x₀^2) →
      (∀ x ∈ ball x₀ r, |U x - W x| ≤ δ) →
      (∀ A ⊆ ball x₀ r, MeasurableSet A →
        ENNReal.ofReal (1-ε) * μ (slopeImage (ball x₀ r) W A) ≤ μ (slopeImage (ball x₀ r) U A) ∧
        μ (slopeImage (ball x₀ r) U A) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x₀ r) W A)) →
      let k := z + a/8*r^2
      let S := {x ∈ ball x₀ r | removePlane U m k x < 0}
      ball x₀ (c*r) ⊆ S ∧ closure S ⊆ closedBall x₀ (r/2) ∧
      ∃ v : E → ℝ, ZeroBoundaryConvex S v ∧
        (∀ A ⊆ S, MeasurableSet A → μ (slopeImage S v A) = μ (slopeImage (ball x₀ r) W A)) ∧
        ∀ x ∈ S, |removePlane U m k x - v x| ≤ a/2*ε*r^2 := by
  obtain ⟨c,hc,hc',hsmall⟩ := inner_radius_exists ha hb
  refine ⟨c,hc,?_⟩
  intro x₀ r hr U W m z δ ε hd he hs hu hw hq hclose hm k S
  obtain ⟨hi,ho,hlo⟩ := tilted_section hr ha hb hc hc' hsmall hd m z hq hclose
  have hsub : closure S ⊆ ball x₀ r := ho.trans (closedBall_subset_ball (half_lt_self hr))
  have hbd : Bornology.IsBounded S := isBounded_ball.subset (subset_closure.trans hsub)
  have hne : S.Nonempty := ⟨x₀,hi (mem_ball_self (mul_pos hc hr))⟩
  obtain ⟨v,hv,hm',h⟩ := replace_on_section μ dir cmp isOpen_ball hu hw he hs hm m k
    (S := S) rfl hsub hbd hne (by positivity : 0 ≤ a/4*r^2) hlo
  refine ⟨hi,ho,v,hv,hm',fun x hx => ?_⟩
  exact (h x hx).trans_eq (by ring)

end P21481

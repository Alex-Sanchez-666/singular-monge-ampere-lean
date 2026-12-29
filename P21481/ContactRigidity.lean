import P21481.ContactExclusion
import P21481.SumRigidity
import P21481.BoundaryNormal
import P21481.NormalSingleton
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

/-- Decomposition direction of Rockafellar 23.8 for the indicator of the closed support. -/
def ContactSum (X : Set E) (u : E → ℝ) : Prop :=
  ∀ y ∈ closure X, ∀ z ∈ slopes (closure X) (dualBall u) y,
    ∃ w ∈ slopes univ (dualBall u) y, ∃ n ∈ outerNormals X y, z = w+n

theorem contact_rigidity (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {m : E} (hm : slopes (ball 0 1) u 0 = {m})
    {y : E} (hy : y ∈ closure X)
    (hball : ∃ x ∈ ball (0:E) 1, x ∈ slopes (closure X) (dualBall u) y)
    (hpair : (slopes (closure X) (dualBall u) y).Nontrivial) :
    y = m ∧ slopes (closure X) (dualBall u) y = outerNormals X m := by
  have hne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hy
    exact hy
  obtain ⟨hz,hsub⟩ := exposed_sum_rigidity ho hne (dual_rank_compact hc y)
    (slopes_nonempty isOpen_univ (dual_convex hc) (mem_univ y))
    (fun _ h => dual_rank_norm hc h) (rock y hy)
    (fun _ he => no_exposed_contact hc hlaw ho hX hfull hb hne hy hball hpair he)
  have h := (dual_pair_iff hc (mem_ball_self one_pos)).mp hz
  rw [hm,mem_singleton_iff] at h
  subst y
  refine ⟨rfl,Subset.antisymm hsub ?_⟩
  intro n hn
  have h0 : (0:E) ∈ slopes (closure X) (dualBall u) m := fun z _ => hz z trivial
  simpa using boundary_contact_ray h0 hn
end P21481

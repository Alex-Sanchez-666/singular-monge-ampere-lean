import P21481.SingletonPoint
import P21481.ConstructedLaw
import P21481.ConstructedRank
import P21481.RankCoverage
import P21481.ConvexMedian
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {J : E → E →L[ℝ] E}

/-- Properties of the probability and the two gradients constructed
from an inverse potential on the desired support. -/
def RealizedTransport (μ : Measure E) (X : Set E) (H : E → ℝ) (F : E → E)
    (p : E → ℝ) : Prop :=
  let u := supportConjugate X H
  let P := μ.withDensity (fun y => ENNReal.ofReal (X.indicator p y))
  IsProbabilityMeasure P ∧ (∀ᵐ y ∂P, y ∈ X) ∧
    ConvexOn ℝ (ball (0:E) 1) u ∧ u 0 = 0 ∧ (rankLaw μ).map (gradient u) = P ∧
    slopes (ball 0 1) u 0 = {(0:E)} ∧ gradient u 0 = 0 ∧
    EqOn (dualBall u) H X ∧ EqOn (gradient (dualBall u)) F X ∧
    gradient (dualBall u) '' X = F '' X

theorem realize_inverse_potential (ho : IsOpen X) (hX : Convex ℝ X)
    (hB : Bornology.IsBounded X) (h0 : H 0 = 0) (hn : ∀ y ∈ X, 0 ≤ H y)
    (hd : ∀ y ∈ X, DifferentiableAt ℝ H y)
    (hs : ∀ y ∈ X, F y ∈ slopes (insert 0 X) H y)
    (hJ : ∀ y ∈ X, HasFDerivAt F (J y) y) (hi : InjOn F X)
    (hr : MapsTo F X (ball 0 1)) (hcov : ∀ᵐ x ∂rankLaw μ, x ∈ F '' X)
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hb : ∀ y ∈ X, c ≤ inverseDensity μ F J y ∧ inverseDensity μ F J y ≤ C) :
    RealizedTransport μ X H F (inverseDensity μ F J) := by
  let u := supportConjugate X H
  have hcv := support_conjugate_convex hB h0 hn
  have hlaw := constructed_gradient_law μ hcv ho.measurableSet hJ hi hr hcov
    (fun y hy => (support_conjugate_pair hB h0 hn hy (hs y hy)).2)
  have hf := supported_density_full μ (p:=inverseDensity μ F J) ho
  have hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X := by rw [hlaw]; exact hf
  have hprob : IsProbabilityMeasure ((rankLaw μ).map (gradient u)) :=
    (Measure.isProbabilityMeasure_map_iff (gradient_measurable u).aemeasurable).mpr
      (rankLaw_probability μ)
  rw [hlaw] at hprob
  obtain ⟨m,hm⟩ := median_of_convex_support hcv (gradient_measurable u)
    (gradient_selection μ hcv) hlaw hX hfull (by
      intro M _
      refine ⟨c,C,hc,hcC,Filter.Eventually.of_forall ?_⟩
      intro y hy
      rw [indicator_of_mem hy.1]
      exact hb y hy.1)
  obtain ⟨hu,hz⟩ := support_conjugate_origin hB h0 hn
  have he : (0:E) = m := by rwa [hm,mem_singleton_iff] at hz
  subst m
  have hF := constructed_rank ho hB h0 hn hr hs hd
  exact ⟨hprob,hf,hcv,hu,hlaw,hm,(singleton_at_point isOpen_ball hcv
    (mem_ball_self one_pos) hm).2.1,constructed_dual hB h0 hn hr hs,hF,hF.image_eq⟩
end P21481

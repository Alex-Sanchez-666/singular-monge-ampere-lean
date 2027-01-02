import P21481.SiteMinimum
import P21481.SiteDerivative
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] (a : ι → ℝ)

theorem site_stationary (hm : ∀ z, siteCost p μ a w ≤ siteCost p μ a z)
    (f : E → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    (∫ x, f (gradient (siteEnvelope p w) x) ∂rankLaw μ) = ∑ i, a i * f (p i) := by
  let A := ∑ i, a i * w i
  let B := ∑ i, a i * f (p i)
  have h (t : ℝ) : ∑ i, a i * siteTilt p w f t i = A + t * B := by
    unfold A B siteTilt
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd : HasDerivAt (fun t : ℝ => A + t * B) B 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A)
  have hmin : IsLocalMin (fun t : ℝ =>
      (∫ x, siteEnvelope p (siteTilt p w f t) x ∂rankLaw μ) - (A + t * B)) 0 := by
    have hz : siteTilt p w f 0 = w := by ext; simp [siteTilt]
    apply Eventually.of_forall
    intro t
    have H := hm (siteTilt p w f t)
    unfold siteCost at H
    rw [h t] at H
    simpa only [hz,zero_mul,add_zero,A] using H
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero ((site_integral_derivative p w μ f hf).sub hd))

end P21481

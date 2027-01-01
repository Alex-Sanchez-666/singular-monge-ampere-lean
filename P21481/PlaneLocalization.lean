import P21481.ContactDimension
import P21481.StrictSlopeOfProjectedMass
import P21481.SingletonPoint
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E]

theorem plane_localization (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : ConvexOn ℝ univ f) {d : ℝ} (hd : 0 < d)
    (hm : ∀ A, MeasurableSet A → μ (slopeImage univ f A) =
      ENNReal.ofReal d * singularRadialMeasure μ A)
    (p e : E) (hp : p ∈ slopes univ f e) (he0 : e ≠ 0) (R : ℝ) (hR : 0 < R) (q : E)
    (hex : ExposesAt ({z | p ∈ slopes univ f z} ∩ closedBall e R) e q)
    (z : E) (hz : p ∈ slopes univ f z) : z = e := by
  apply weighted_localization μ (O:=univ) isOpen_univ (convex_univ)
    (fun _ _ _ _ => by simp) (w:=fun _ => (1:ℝ≥0∞)) (α:=1) one_pos
    measurable_const (concaveOn_const _ convex_univ) (fun _ _ => by simp)
    (ENNReal.ofReal_pos.mpr hd) ENNReal.ofReal_ne_top hc (by simp) _ p e hp he0 R hR q hex z hz
  intro A hA
  simpa using hm A hA

end
end P21481

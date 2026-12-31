import P21481.PolarRayIntegral
import P21481.PolarSecantBound
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
noncomputable def polarSpeed (B : ℝ → NonemptyCompacts E) (v : ℝ) (θ : E) : ℝ :=
  (bodyGain (B v) θ 0 - v * ((supportRadius B v θ).toReal)⁻¹) /
    bodyGain (B v) θ 0 ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem polarRay_right (B : ℝ → NonemptyCompacts E) (θ : E) {v : ℝ} (hv : 0 < v)
    (hc : ConcaveOn ℝ (Ioi 0) (fun t => bodyGain (B t) θ 0))
    (hm : MonotoneOn (fun t => bodyGain (B t) θ 0) (Ioi 0))
    (hs : ∀ t > v, v * bodyGain (B t) θ 0 ≤ t * bodyGain (B v) θ 0)
    (hr : 0 < (supportRadius B v θ).toReal)
    (hh : v ≤ bodyGain (B v) θ 0 * (supportRadius B v θ).toReal) :
    HasDerivWithinAt (fun t => polarRay B t θ) (polarSpeed B v θ) (Ioi v) v ∧
    ∀ t > v, ‖slope (fun w => polarRay B w θ) v t‖ ≤ polarRay B v θ / v := by
  let H := fun t => bodyGain (B t) θ 0
  let d := derivWithin H (Ioi v) v
  have hp : 0 < H v := pos_of_mul_pos_left (hv.trans_le hh) hr.le
  have he (t : ℝ) (ht : v ≤ t) : polarRay B t θ = t / H t :=
    polarRay_eq B (hv.trans_le ht) (hp.trans_le (hm hv (hv.trans_le ht) ht))
  have hd : 0 < d := by
    by_contra! hn
    change 0 < ((ENNReal.ofReal d)⁻¹).toReal at hr
    simp [ENNReal.ofReal_eq_zero.mpr hn] at hr
  have hi : ((supportRadius B v θ).toReal)⁻¹ = d := by
    change (((ENNReal.ofReal d)⁻¹).toReal)⁻¹ = d
    rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal hd.le,inv_inv]
  constructor
  · have h := (hasDerivAt_id' v).hasDerivWithinAt.fun_div (concave_right_derivative hc hv) hp.ne'
    rw [polarSpeed,hi]
    simp only [one_mul] at h
    exact h.congr (fun t ht => he t (le_of_lt ht)) (he v le_rfl)
  intro t ht
  have h := polar_secant_bound (H := H) hv ht hp (hm hv (hv.trans ht) ht.le) (hs t ht)
  simp only [slope_def_field,he t ht.le,he v le_rfl] at h ⊢
  exact h

end P21481

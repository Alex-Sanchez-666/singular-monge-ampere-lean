import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import P21481.AngularIntegral
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : E} {W : Set E} {k : E → ℝ} {a : ℕ}

theorem angularIntegral_euler (ha : 0 < a) (ho : IsOpen W) (hc : Convex ℝ W)
    (h0 : 0 ∈ W) (hk : ContinuousOn k W) (hw : w ∈ W)
    {p : E} (hd : HasFDerivAt (angularIntegral a k) (innerSL ℝ p) w) :
    (a:ℝ)*angularIntegral a k w + ⟪p,w⟫ = k w := by
  let S := (fun r : ℝ => r • w) ⁻¹' W
  let g := fun r : ℝ => r^(a-1)*k (r • w)
  have hr : Continuous (fun r : ℝ => r • w) := by fun_prop
  have hs : IsOpen S := ho.preimage hr
  have h1 : (1:ℝ) ∈ S := by simpa [S] using hw
  have hsub : uIcc (0:ℝ) 1 ⊆ S := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change t • w ∈ W
    simpa using hc hw h0 ht.1 (sub_nonneg.mpr ht.2) (by ring : t+(1-t)=1)
  have hg : ContinuousOn g S :=
    (continuousOn_id.pow _).mul (hk.comp hr.continuousOn (fun _ h => h))
  have hi := intervalIntegral.integral_hasDerivAt_right
    ((hg.mono hsub).intervalIntegrable) (hg.stronglyMeasurableAtFilter hs 1 h1)
    (hg.continuousAt (hs.mem_nhds h1))
  have hw' := (hasDerivAt_id' (1:ℝ)).smul_const w
  have hv := (show HasFDerivAt (angularIntegral a k) (innerSL ℝ p) ((1:ℝ) • w)
      by simpa using hd).comp_hasDerivAt (1:ℝ) hw'
  have hj := ((hasDerivAt_id' (1:ℝ)).pow a).mul hv
  have he := hj.unique (hi.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => angularIntegral_rescale ha k w t)))
  simpa [g,add_comm] using he
end P21481

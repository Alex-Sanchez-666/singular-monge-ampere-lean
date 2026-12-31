import P21481.RightSupportCutoff
import P21481.LimitSupportMono
import P21481.RadiusCompare
open scoped ENNReal
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem limit_radius_cutoff [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {R : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) R)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (θ : E) :
    let d := derivWithin (fun t => bodyGain (B t) θ 0) (Ioi v) v
    let radius := (ENNReal.ofReal d)⁻¹
    0 ≤ d ∧ (radius < ENNReal.ofReal r → ∃ U : Set E, IsOpen U ∧ r • θ ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) v = ∅) ∧
    (ENNReal.ofReal r < radius → ∀ᶠ w in 𝓝[>] v,
      ∃ U : Set E, IsOpen U ∧ r • θ ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) w = slopeImage univ (u i) S) := by
  let H := fun t => bodyGain (B t) θ 0
  let d := derivWithin H (Ioi v) v
  have hc : ConcaveOn ℝ (Ioi 0) H := limit_support_concave u hn hb A B ha hA θ
  have hm : MonotoneOn H (Ioi 0) := limit_support_mono u A B ha hA θ
  have hw : v < v+1 := by linarith
  have hw' := hv.trans hw
  have hd : 0 ≤ d := by
    apply le_trans _ (hc.slope_le_of_hasDerivWithinAt_Ioi hv hw' hw
      (concave_right_derivative hc hv))
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hm hv hw' hw.le)) (sub_nonneg.mpr hw.le)
  have ht := right_support_cutoff u hn h0 hb A B ha hA hv hr θ
  exact ⟨hd,fun h => ht.1 ((radius_compare hd).2.mp h),
    fun h => ht.2 ((radius_compare hd).1.mp h)⟩

end P21481

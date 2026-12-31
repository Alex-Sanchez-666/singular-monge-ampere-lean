import P21481.StableHeightCutoff
import P21481.BodyGainRadial
import P21481.RightGainSign
import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_secant_cutoff [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {R : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) R)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {v r d : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (θ : E)
    (hd : HasDerivWithinAt (fun t => bodyGain (B t) θ 0) d (Ioi v) v) :
    (1 < r*d → ∃ U : Set E, IsOpen U ∧ r • θ ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) v = ∅) ∧
    (r*d < 1 → ∀ᶠ w in 𝓝[>] v,
      ∃ U : Set E, IsOpen U ∧ r • θ ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) w = slopeImage univ (u i) S) := by
  have hc (w : ℝ) (hw : v < w) := stable_height_cutoff u hn h0 hb hv.le hw
    (fun i => ha i v hv) (fun i => ha i w (hv.trans hw)) (hA v hv) (hA w (hv.trans hw)) (r • θ)
  constructor
  · intro h
    obtain ⟨w,he,hw⟩ := (((right_gain_sign hd).1 h).and self_mem_nhdsWithin).exists
    apply (hc w hw).1
    rwa [bodyGain_radial _ _ hr,bodyGain_radial _ _ hr]
  intro h
  filter_upwards [(right_gain_sign hd).2 h,self_mem_nhdsWithin] with w he hw
  apply (hc w hw).2
  rwa [bodyGain_radial _ _ hr,bodyGain_radial _ _ hr]

end P21481

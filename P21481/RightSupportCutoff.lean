import P21481.LimitSupportConcave
import P21481.ConcaveRightDerivative
import P21481.RadialSecantCutoff
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem right_support_cutoff [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {R : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) R)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (θ : E) :
    let d := derivWithin (fun t => bodyGain (B t) θ 0) (Ioi v) v
    (1 < r*d → ∃ U : Set E, IsOpen U ∧ r • θ ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) v = ∅) ∧
    (r*d < 1 → ∀ᶠ w in 𝓝[>] v,
      ∃ U : Set E, IsOpen U ∧ r • θ ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) w = slopeImage univ (u i) S) := by
  have hc := limit_support_concave u hn hb A B ha hA θ
  exact radial_secant_cutoff u hn h0 hb A B ha hA hv hr θ (concave_right_derivative hc hv)

end P21481

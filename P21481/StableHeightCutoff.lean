import P21481.BodyGainStrict
import P21481.OpenHeightCutoff
import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stable_height_cutoff [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {R : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) R)
    {v w : ℝ} (hv : 0 ≤ v) (hw : v < w)
    {A B : ℕ → NonemptyCompacts E} {K L : NonemptyCompacts E}
    (ha : ∀ i, (A i : Set E) = sectionAt univ (u i) v)
    (hb' : ∀ i, (B i : Set E) = sectionAt univ (u i) w)
    (hA : Tendsto A atTop (𝓝 K)) (hB : Tendsto B atTop (𝓝 L)) (x : E) :
    (bodyGain K x v < bodyGain L x w →
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) v = ∅) ∧
    (bodyGain L x w < bodyGain K x v →
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U,
        slopeImage univ (u i) S ∩ sectionAt univ (u i) w = slopeImage univ (u i) S) := by
  have hc i := open_height_cutoff (hn i) (h0 i) (hb i) hv hw
  constructor
  · intro h
    obtain ⟨U,ho,hx,he⟩ := bodyGain_strict hA hB h
    refine ⟨U,ho,hx,?_⟩
    filter_upwards [he] with i hi
    intro S hS
    apply (hc i).2.2.1 S
    intro y hy
    simpa only [mem_ofPred_eq,bodyGain,heightGain,ha,hb'] using hi y (hS hy)
  intro h
  obtain ⟨U,ho,hx,he⟩ := bodyGain_strict hB hA h
  refine ⟨U,ho,hx,?_⟩
  filter_upwards [he] with i hi
  intro S hS
  apply (hc i).2.2.2 S
  intro y hy
  simpa only [mem_ofPred_eq,bodyGain,heightGain,ha,hb'] using hi y (hS hy)

end P21481

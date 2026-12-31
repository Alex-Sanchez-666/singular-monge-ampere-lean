import P21481.BodyGainLimit
import P21481.BodyGainRank
import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem limit_support_mono [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) (θ : E) :
    MonotoneOn (fun t => bodyGain (B t) θ 0) (Ioi 0) := by
  intro v hv w hw h
  have ht (t : ℝ) (ht : 0 < t) := bodyGain_tendsto 0 (hA t ht)
    (tendsto_const_nhds (x := θ)) (bodyGain_rank_continuous _ _).continuousAt
  apply le_of_tendsto_of_tendsto (ht v hv) (ht w hw)
  filter_upwards with i
  obtain ⟨y,hy,he⟩ := (bodyGain_greatest (A i v) θ 0).1
  have hy' : y ∈ (A i w : Set E) := by
    rw [ha i v hv] at hy
    rw [ha i w hw]
    exact fun z hz => (hy z hz).trans h
  exact (bodyGain_greatest (A i w) θ 0).2 ⟨y,hy',he⟩

end P21481

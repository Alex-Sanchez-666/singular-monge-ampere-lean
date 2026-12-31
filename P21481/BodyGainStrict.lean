import P21481.BodyGainRank
import P21481.BodyGainLimit
import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bodyGain_strict [FiniteDimensional ℝ E] {A B : ℕ → NonemptyCompacts E}
    {K L : NonemptyCompacts E} {x : E} {v w : ℝ}
    (hA : Tendsto A atTop (𝓝 K)) (hB : Tendsto B atTop (𝓝 L))
    (h : bodyGain K x v < bodyGain L x w) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ i in atTop, ∀ y ∈ U, bodyGain (A i) y v < bodyGain (B i) y w := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hx : Tendsto (@Prod.snd ℕ E) l (𝓝 x) := tendsto_snd
  have hi : Tendsto (@Prod.fst ℕ E) l atTop := tendsto_fst
  have ha := bodyGain_tendsto v (hA.comp hi) hx (bodyGain_rank_continuous K v).continuousAt
  have hb := bodyGain_tendsto w (hB.comp hi) hx (bodyGain_rank_continuous L w).continuousAt
  obtain ⟨S,hS,T,hT,hm⟩ := Filter.mem_prod_iff.mp (ha.eventually_lt hb h)
  obtain ⟨U,hU,hu,hxU⟩ := _root_.mem_nhds_iff.mp hT
  refine ⟨U,hu,hxU,?_⟩
  filter_upwards [hS] with i hi'
  exact fun y hy => hm (show (i,y) ∈ S ×ˢ T from ⟨hi',hU hy⟩)

end P21481

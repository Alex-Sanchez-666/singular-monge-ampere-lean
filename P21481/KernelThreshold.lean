import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
open Set Filter Topology
namespace P21481

theorem kernel_threshold {β : ℝ} (hb : 0 < β) (B : ℝ) :
    ∃ m : ℝ, m < 1 ∧ ∀ x : ℝ, m < x → x < 1 → B < (1-x)^(-β) := by
  have h := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hb)).eventually
    (eventually_gt_atTop B)
  obtain ⟨t,ht,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < t at ht
  refine ⟨1-t,by linarith,?_⟩
  intro x h1 h2
  exact hh (show 1-x ∈ Ioo 0 t from ⟨by linarith,by linarith⟩)

theorem kernel_closed_sublevels {E : Type*} [TopologicalSpace E]
    {q k : E → ℝ} {W : Set E} {m β : ℝ}
    (hW : ∀ z, z ∈ W ↔ q z < 1) (hq : Continuous q)
    (hk : ContinuousOn k W) (hb : 0 < β) (hm : m < 1)
    (he : ∀ z ∈ W, m < q z → k z = (1-q z)^(-β)) (B : ℝ) :
    IsClosed {w ∈ W | k w ≤ B} := by
  obtain ⟨t,ht,h⟩ := kernel_threshold hb B
  let S := {w | q w ≤ max m t}
  have hs : S ⊆ W := fun w hw => (hW w).mpr (lt_of_le_of_lt hw (max_lt hm ht))
  have hu : {w ∈ W | k w ≤ B} = {w ∈ S | k w ≤ B} := by
    ext w
    constructor
    · rintro ⟨hw,hk'⟩
      refine ⟨?_,hk'⟩
      by_contra hn
      obtain ⟨h1,h2⟩ := max_lt_iff.mp (lt_of_not_ge (show ¬ q w ≤ max m t from hn))
      rw [he w hw h1] at hk'
      exact (h _ h2 ((hW w).mp hw)).not_ge hk'
    · exact fun hw => ⟨hs hw.1,hw.2⟩
  rw [hu]
  exact (show IsClosed S from isClosed_le hq continuous_const).isClosed_le
    (hk.mono hs) continuousOn_const
end P21481

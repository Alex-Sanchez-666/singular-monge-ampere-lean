import P21481.ConeExpansion
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


omit [NormedSpace ℝ E] in
theorem thin_collar {U : Set E} {δ : E → ℝ} {β c ε : ℝ}
    (ho : IsOpen W) (hw : IsCompact (closure W))
    (hu : IsOpen U) (hf : frontier W ⊆ U)
    (hd : Continuous δ) (hz : ∀ w ∈ frontier W, δ w = 0)
    (hb : 0 < β) (hc : 0 < c) (he : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ W ∧ W \ K ⊆ U ∧
      ∀ w ∈ W \ K, δ w ≤ c*ε^2 ∧ (δ w)^β ≤ ε := by
  let T := U ∩ {w | δ w < c*ε^2} ∩ {w | (δ w)^β < ε}
  have ht : IsOpen T := (hu.inter (isOpen_lt hd continuous_const)).inter
    (isOpen_lt (hd.rpow_const (fun _ => Or.inr hb.le)) continuous_const)
  have hfront : frontier W ⊆ T := by
    intro w h
    exact ⟨⟨hf h,show δ w < c*ε^2 by rw [hz w h]; positivity⟩,
      show (δ w)^β < ε by rw [hz w h,Real.zero_rpow hb.ne']; exact he⟩
  have hsub : W \ (closure W \ T) ⊆ T := by
    intro x hx
    exact Classical.byContradiction fun hn => hx.2 ⟨subset_closure hx.1,hn⟩
  refine ⟨closure W \ T, hw.inter_right ht.isClosed_compl,?_,
    fun _ h => (hsub h).1.1,fun _ h => ⟨(hsub h).1.2.le,(hsub h).2.le⟩⟩
  intro w h
  by_contra hn
  exact h.2 (hfront (by rw [frontier,ho.interior_eq]; exact ⟨h.1,hn⟩))
end P21481

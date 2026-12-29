import P21481.CompactJet
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem kernel_line_bound {K : Set E} {c : ℝ}
    (ho : IsOpen W) (hk : ContDiffOn ℝ ∞ f W) (hp : ∀ w ∈ W, 0 ≤ f w)
    (hK : IsCompact K) (hi : K ⊆ W) (hc : 0 < c)
    (hb : ∀ w ∈ K, ∀ v, c*‖v‖^2 ≤ lineSecond f w v)
    (he : ∀ w ∈ W, w ∉ K → 0 < f w ∧ ∀ v,
      (lineFirst f w v)^2 ≤ f w*lineSecond f w v) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ W, ∀ v, 0 ≤ lineSecond f w v ∧
      (lineFirst f w v)^2 ≤ (M+f w)*lineSecond f w v := by
  obtain ⟨B,hB,h⟩ := compact_line_estimates (γ:=0) (R:=fun _ => 0) ho hk
    contDiffOn_const hK hi hc hb
  refine ⟨B+1,by positivity,?_⟩
  intro w hw v
  by_cases hh : w ∈ K
  · rcases h w hh v with ⟨hq,hd,_⟩ | ⟨_,hbad,_⟩
    · exact ⟨hq,hd.trans (mul_le_mul_of_nonneg_right (by linarith [hp w hw]) hq)⟩
    · exact (lt_irrefl _ hbad).elim
  obtain ⟨hpos,hd⟩ := he w hw hh
  have hq := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hd v)) hpos
  exact ⟨hq,(hd v).trans (mul_le_mul_of_nonneg_right (by linarith) hq)⟩
end P21481

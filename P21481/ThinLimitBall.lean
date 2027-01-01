import P21481.ProjectedBallEventually
import P21481.ThinPlaneSubsequence
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace

theorem thin_limit_ball {K : NonemptyCompacts E} {A : ℕ → NonemptyCompacts E}
    (ha : Tendsto A atTop (𝓝 K)) (hc : ∀ n, Convex ℝ (A n : Set E))
    (V : ℕ → Submodule ℝ E) {k : ℕ} (hk : ∀ n, Module.finrank ℝ (V n) = k)
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, ∀ x ∈ (A n : Set E), ‖x - (V n).starProjection x‖ ≤ δ n)
    (hm : k ≤ Module.finrank ℝ (Submodule.span ℝ (K : Set E)))
    (hb : Module.finrank ℝ (Submodule.span ℝ (K : Set E)) = k →
      (K : Set E) = (Submodule.span ℝ (K : Set E)).subtype '' closedBall 0 (1/2)) :
    Module.finrank ℝ (Submodule.span ℝ (K : Set E)) = k ∧
    ∀ᶠ n in atTop, closedBall 0 (1/4) ⊆ (V n).orthogonalProjectionOnto '' (A n : Set E) := by
  obtain ⟨W,_,_,hw,hsub,_⟩ := thin_plane_subsequence ha V hk hd ht
  have he := le_antisymm ((Submodule.finrank_mono hsub).trans_eq hw) hm
  refine ⟨he,?_⟩
  by_contra h
  rw [eventually_atTop] at h
  have bad (n : ℕ) : ∃ i ≥ n, ¬ closedBall 0 (1/4) ⊆
      (V i).orthogonalProjectionOnto '' (A i : Set E) := by
    by_contra h'
    exact h ⟨n,fun i hi => Classical.byContradiction fun hbad => h' ⟨i,hi,hbad⟩⟩
  choose i hi hbad using bad
  have hι : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨Z,φ,hφ,hz,hsub',hp⟩ := thin_plane_subsequence (ha.comp hι) (V ∘ i)
    (fun n => hk (i n)) (hd.comp hι) (fun n => ht (i n))
  have heq := Submodule.eq_of_le_of_finrank_eq hsub' (he.trans hz.symm)
  have hK := hb he
  rw [heq] at hK
  have hgood := projected_ball_eventually (W:=fun n => V (i (φ n)))
    (fun n => hc (i (φ n))) ((ha.comp hι).comp hφ.tendsto_atTop) hp
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/4 < 1/2) hK
  obtain ⟨n,hn⟩ := hgood.exists
  exact hbad (φ n) hn

end P21481

import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_level_contact {D K : Set E} {G : E → ℝ} {d : ℕ}
    (he : ∀ t : ℝ, 0 < t → t • K =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {x y : E} {t : ℝ} (ht : 0 < t) (hy : y ∈ D)
    (hg : G y = t^(d+1)) (hx : x ∈ slopes D G y) :
    ∃ Y ∈ K, y = t • Y ∧ ∀ z ∈ K, ⟪x,z⟫ ≤ ⟪x,Y⟫ := by
  have hm : y ∈ t • K := by
    rw [he t ht]
    exact subset_closure (show (y,t^(d+1)) ∈ {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}
      from ⟨hy,hg.le⟩)
  obtain ⟨Y,hY,hYy⟩ := hm
  refine ⟨Y,hY,hYy.symm,fun z hz => ?_⟩
  have hs : closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} ⊆
      {p : E × ℝ | G y + ⟪x,p.1-y⟫ ≤ p.2} := by
    apply closure_minimal _ (isClosed_le (continuous_const.add
      (continuous_const.inner (continuous_fst.sub continuous_const))) continuous_snd)
    exact fun p hp => (hx _ hp.1).trans hp.2
  have hz' : t • z ∈ t • K := ⟨z,hz,rfl⟩
  rw [he t ht] at hz'
  have h : G y + ⟪x,t • z - y⟫ ≤ t^(d+1) := hs hz'
  rw [hg, ← hYy,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at h
  exact le_of_mul_le_mul_left (by linarith) ht

end P21481

import P21481.LimitHeightTendsto
import P21481.EntireDualRank
import P21481.LimitHeight
import P21481.SectionRankBound
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℕ → E → ℝ} {A : ℕ → ℝ → NonemptyCompacts E} {B : ℝ → NonemptyCompacts E}

theorem limit_height_gradient (hc : ∀ i, ConvexOn ℝ univ (u i)) (h0 : ∀ i, u i 0 = 0)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {v : ℝ} (hv : 0 < v) {y : E} (hy : y ∈ interior (B v : Set E))
    (hd : DifferentiableAt ℝ (limitHeight B) y)
    (hi : ∀ i, y ∈ interior (sectionAt univ (u i) v) → DifferentiableAt ℝ (entireDual (u i)) y) :
    Tendsto (fun i => gradient (entireDual (u i)) y) atTop (𝓝 (gradient (limitHeight B) y)) := by
  let F := fun i => gradient (entireDual (u i)) y
  have hy' : y ∈ heightDomain B := ⟨v,hv,hy⟩
  have ht := fun z (hz : z ∈ heightDomain B) => limit_height_tendsto hc h0 ha hA hz
  obtain ⟨r,hr,hh⟩ := eventual_section_ball ha hA hv hy
  have he : ∀ᶠ i in atTop, y ∈ slopes univ (u i) (F i) ∧ F i ∈ closedBall (0:E) (v/r) := by
    filter_upwards [hh] with i hb
    have hiy := mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds y hr) hb)
    obtain ⟨x,hx⟩ := section_interior_has_rank (hc i) (h0 i) hiy
    have heq : F i = x := entireDual_rank hiy (hi i hiy) hx
    rw [heq]
    exact ⟨hx,mem_closedBall_zero_iff.mpr (section_rank_bound (h0 i) hv hr hb hx)⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨p,_,φ,hφ,hp⟩ := (isCompact_closedBall (0:E) (v/r)).tendsto_subseq'
    (x := F ∘ ψ) (hψ.eventually (he.mono fun _ h => h.2)).frequently
  have hj := hψ.comp hφ.tendsto_atTop
  have hsl : p ∈ slopes (heightDomain B) (limitHeight B) y := by
    intro z hz
    apply le_of_tendsto_of_tendsto (((ht y hy').comp hj).add (hp.inner tendsto_const_nhds))
      ((ht z hz).comp hj)
    obtain ⟨w,hw,hz'⟩ := hz
    obtain ⟨s,hs,hb⟩ := eventual_section_ball ha hA hw hz'
    filter_upwards [hj.eventually he,hj.eventually hb] with i hi' hb'
    let n := ψ (φ i)
    change entireDual (u n) y + ⟪F n,z-y⟫ ≤ entireDual (u n) z
    change y ∈ slopes univ (u n) (F n) ∧ _ at hi'
    change closedBall z s ⊆ sectionAt univ (u n) w at hb'
    rw [entireDual_eq hi'.1,inner_sub_right,real_inner_comm z (F n),real_inner_comm y (F n)]
    linarith [entireDual_lower (hb' (mem_closedBall_self hs.le)) (F n)]
  have hpe := gradient_eq_slope (heightDomain_open B) hy' hd hsl
  rw [hpe]
  exact ⟨φ,hp⟩

end P21481

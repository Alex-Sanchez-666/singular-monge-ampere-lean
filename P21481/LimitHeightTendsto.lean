import P21481.EventualSectionRanks
import P21481.LimitHeight
import P21481.SectionRankBound
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℕ → E → ℝ} {A : ℕ → ℝ → NonemptyCompacts E} {B : ℝ → NonemptyCompacts E}

theorem limit_height_tendsto (hc : ∀ i, ConvexOn ℝ univ (u i)) (h0 : ∀ i, u i 0 = 0)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) {y : E} (hy : y ∈ heightDomain B) :
    Tendsto (fun i => entireDual (u i) y) atTop (𝓝 (limitHeight B y)) := by
  let T := {v : ℝ | 0 < v ∧ y ∈ (B v : Set E)}
  obtain ⟨M,hM⟩ := eventual_section_ranks hc h0 ha hA hy
  obtain ⟨v,hv,hv'⟩ := hy
  have hn : T.Nonempty := ⟨v,hv,interior_subset hv'⟩
  have hb : BddBelow T := ⟨0,fun _ h => h.1.le⟩
  obtain ⟨r,hr,he⟩ := eventual_section_ball ha hA hv hv'
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a h
    by_cases ha' : a < 0
    · filter_upwards [he] with i hi
      exact ha'.trans_le (entireDual_bounds (h0 i) (hi (mem_closedBall_self hr.le))).1
    obtain ⟨b,hab,hb'⟩ := exists_between h
    have hp : 0 < b := (le_of_not_gt ha').trans_lt hab
    have hout : y ∉ B b := fun hyb => hb'.not_ge (csInf_le hb (show b ∈ T from ⟨hp,hyb⟩))
    filter_upwards [he,eventual_body_outside (hA b hp) hout] with i hi hn'
    by_contra! hle
    apply hn'
    change y ∈ (A i b : Set E)
    rw [ha i b hp]
    exact sectionAt_mono (hle.trans hab.le)
      (entireDual_bounds (h0 i) (hi (mem_closedBall_self hr.le))).2.2
  intro a h
  obtain ⟨b,hyb,hba⟩ := exists_lt_of_csInf_lt hn h
  obtain ⟨p,hp,ht⟩ := body_limit_approx (hA b hyb.1) hyb.2
  have hlim : Tendsto (fun i => b + ‖y-p i‖ * M) atTop (𝓝 b) := by
    simpa using (((tendsto_const_nhds (x := y)).sub ht).norm.mul_const M).const_add b
  filter_upwards [hM,hlim.eventually (gt_mem_nhds hba)] with i hi hsmall
  obtain ⟨x,hx,hbound⟩ := hi
  have hpi : p i ∈ (A i b : Set E) := hp i
  rw [ha i b hyb.1] at hpi
  rw [entireDual_eq hx]
  have hh := (real_inner_le_norm (y-p i) x).trans
    (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))
  rw [inner_sub_left] at hh
  exact lt_of_le_of_lt (by linarith [hpi x (mem_univ _)]) hsmall

end P21481

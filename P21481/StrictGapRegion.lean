import P21481.ConeWall
open Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem strict_gap_region {O : Set E} {V W : E → ℝ}
    (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (hv : ContinuousOn V (closure O)) (hw : ContinuousOn W (closure O))
    (hf : ∀ y ∈ frontier O, W y ≤ V y)
    {x : E} (hx : x ∈ O) (hh : V x < W x) :
    ∃ (c b : ℝ) (G : Set E), 1 < c ∧ IsOpen G ∧ G.Nonempty ∧ closure G ⊆ O ∧
      (∀ y ∈ G, V y < c * W y + b) ∧ (∀ y ∈ frontier G, c * W y + b ≤ V y) := by
  obtain ⟨z,_,hz⟩ := hb.isCompact_closure.exists_isMaxOn ⟨x,subset_closure hx⟩ hw
  let δ := (W x - V x)/2
  have hd : 0 < δ := by unfold δ; linarith
  have h : ContinuousAt (fun t : ℝ => t * W x + ((1-t)*W z - δ)) 1 := by fun_prop
  obtain ⟨c,hl,hc⟩ := ((h.continuousWithinAt (s:=Ioi 1)).tendsto.eventually
    (Ioi_mem_nhds (show V x < 1 * W x + ((1-1)*W z - δ) by unfold δ; linarith)) |>.and
    self_mem_nhdsWithin).exists
  change 1 < c at hc
  let b := (1-c)*W z - δ
  let U := fun y => c * W y + b
  have hu : ContinuousOn U (closure O) := (continuousOn_const.mul hw).add continuousOn_const
  let G := {y ∈ O | V y < U y}
  have hg : IsOpen G := strict_comparison_open ho (hv.mono subset_closure) (hu.mono subset_closure)
  have hk : closure G ⊆ {y ∈ closure O | V y ≤ U y} :=
    closure_minimal (fun _ hy => ⟨subset_closure hy.1,hy.2.le⟩)
      (isClosed_closure.isClosed_le hv hu)
  have hs : closure G ⊆ O := by
    intro y hy
    obtain ⟨h1,h2⟩ := hk hy
    by_contra hn
    have h3 := hf y ⟨h1,fun h => hn (interior_subset h)⟩
    have h4 : W y ≤ W z := hz h1
    unfold U b at h2
    nlinarith
  refine ⟨c,b,G,hc,hg,⟨x,hx,hl⟩,hs,fun _ hy => hy.2,?_⟩
  intro y hy
  rw [frontier,hg.interior_eq] at hy
  exact le_of_not_gt (fun h => hy.2 ⟨hs hy.1,h⟩)

end P21481

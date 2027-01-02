import P21481.BMGrid
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

theorem bm_ball_box (x : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ball x r = bmBox (fun i => x i - r) (fun i => x i + r) := by
  ext y
  rw [mem_ball,dist_pi_lt_iff hr]
  apply forall_congr'
  intro i
  rw [Real.dist_eq,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem bm_grid_between {U K : Set (ι → ℝ)} (hu : IsOpen U) (hf : volume U ≠ ∞)
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ A T, BMGrid A T ∧ K ⊆ A ∧ A ⊆ U := by
  classical
  obtain ⟨R,hR,hb⟩ := hk.isBounded.exists_pos_norm_le
  choose r hr hr' using fun x : K => Metric.isOpen_iff.mp hu x.val (hs x.property)
  let D (x : K) := ball x.val (r x)
  obtain ⟨s,hcov⟩ := hk.elim_finite_subcover D (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  let A := ball (0 : ι → ℝ) (R+1) ∩ ⋃ x ∈ s, D x
  have hA : A ⊆ U := by
    intro y hy
    obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp hy.2
    exact hr' x hx
  let L (x : K) (i : ι) := x.val i - r x
  let H (x : K) (i : ι) := x.val i + r x
  let T := s.biUnion fun x => Finset.univ.biUnion fun i : ι =>
    ({(i,L x i),(i,H x i)} : Finset (ι × ℝ))
  refine ⟨A,T,?_,fun y hy => ⟨?_, hcov hy⟩,hA⟩
  · have he := bm_ball_box (0 : ι → ℝ) (show 0 < R+1 by linarith)
    refine ⟨isOpen_ball.inter (isOpen_biUnion fun _ _ => isOpen_ball),
      measure_ne_top_of_subset hA hf,_,_,inter_subset_left.trans he.subset,?_⟩
    intro y hy z hz hc
    obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp hy.2
    refine ⟨he.symm.subset hz,mem_iUnion₂.mpr ⟨x,hx,?_⟩⟩
    have hl : y ∈ bmBox (L x) (H x) := (bm_ball_box x.val (hr x)).subset hy'
    apply (bm_ball_box x.val (hr x)).symm.subset
    intro i
    have ht : ({(i,L x i),(i,H x i)} : Finset (ι × ℝ)) ⊆ T :=
      fun _ h => Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,h⟩⟩
    exact ⟨(hc (i,L x i) (ht (by simp))).2 (hl i).1,
      (hc (i,H x i) (ht (by simp))).1 (hl i).2⟩
  rw [mem_ball,dist_zero_right]
  exact (hb y hy).trans_lt (by linarith)
end P21481

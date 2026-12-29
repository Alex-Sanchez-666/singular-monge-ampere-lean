import P21481.RankSublevel
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

variable {C : Set E} {F : E → E} {d : ℕ}
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem rankSublevel_open (ho : IsOpen C) (hf : ∀ z ∈ C, ContinuousAt F z) :
    IsOpen (rankSublevel C F) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (ho.mem_nhds hz.1) ((hf z hz.1).norm.eventually (gt_mem_nhds hz.2))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem rankSublevel_edge (hf : ∀ z ∈ C, ContinuousAt F z)
    (hx : x ∈ closure (rankSublevel C F)) (hc : x ∈ C) : ‖F x‖ ≤ 1 := by
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    ((hf x hc).norm.eventually (lt_mem_nhds hn))).exists
  exact hz.2.not_gt hz'

omit [FiniteDimensional ℝ E] in
theorem rankSublevel_contract (hd : 0 < d)
    (hC : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C)
    (hF : ∀ z ∈ C, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z)
    (hf : ∀ z ∈ C, ContinuousAt F z) (hx : x ∈ closure (rankSublevel C F))
    (hc : x ∈ C) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    r • x ∈ rankSublevel C F := by
  refine ⟨hC x hc r hr,?_⟩
  rw [hF _ hc _ hr,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (rankSublevel_edge hf hx hc)).trans_lt
    (pow_lt_one₀ hr.le hr' hd.ne')

omit [FiniteDimensional ℝ E] in
theorem rankSublevel_chord (hc : StrictConvexOn ℝ C (fun z => ‖F z‖^2))
    (hx : x ∈ C) (hy : y ∈ C) (hx' : ‖F x‖ ≤ 1) (hy' : ‖F y‖ ≤ 1) (hne : x ≠ y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1) :
    s • x + t • y ∈ rankSublevel C F := by
  refine ⟨hc.1 hx hy hs.le ht.le hst,?_⟩
  have h := hc.2 hx hy hne hs ht hst
  simp only [smul_eq_mul] at h
  have hlo := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hs.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 2) ht.le)
  nlinarith only [h,hlo,hst,sq_nonneg (‖F (s • x + t • y)‖ - 1)]
end P21481

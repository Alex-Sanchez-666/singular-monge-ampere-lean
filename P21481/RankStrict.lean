import P21481.RankChords
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

variable {C : Set E} {F : E → E} {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem rankSublevel_strict (hd : 0 < d) (ho : IsOpen C)
    (hC : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C)
    (hF : ∀ z ∈ C, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z)
    (hf : ∀ z ∈ C, ContinuousAt F z)
    (hl : closure (rankSublevel C F) ⊆ insert 0 C)
    (hc : StrictConvexOn ℝ C (fun z => ‖F z‖^2)) :
    StrictConvex ℝ (closure (rankSublevel C F)) := by
  intro u hu v hv hne s t hs ht hst
  apply interior_maximal subset_closure (rankSublevel_open ho hf)
  rcases hl hu with h|h
  · have hu0 : u = 0 := h
    have hv' : v ∈ C := (hl hv).resolve_left (fun hv0 => hne (hu0.trans (Eq.symm hv0)))
    rw [hu0,smul_zero,zero_add]
    exact rankSublevel_contract hd hC hF hf hv hv' ht (by linarith)
  rcases hl hv with h'|h'
  · have hv0 : v = 0 := h'
    rw [hv0,smul_zero,add_zero]
    exact rankSublevel_contract hd hC hF hf hu h hs (by linarith)
  exact rankSublevel_chord hc h h' (rankSublevel_edge hf hu h)
    (rankSublevel_edge hf hv h') hne hs ht hst

omit [FiniteDimensional ℝ E] in
theorem rankSublevel_convex (hc : StrictConvexOn ℝ C (fun z => ‖F z‖^2)) :
    Convex ℝ (rankSublevel C F) := by
  intro u hu v hv s t hs ht hst
  rcases hs.eq_or_lt with h|hs
  · simp [← h] at hst
    simpa [← h,hst] using hv
  rcases ht.eq_or_lt with h|ht
  · simp [← h] at hst
    simpa [← h,hst] using hu
  by_cases hn : u = v
  · rw [hn,← add_smul,hst,one_smul]
    exact hv
  exact rankSublevel_chord hc hu.1 hv.1 hu.2.le hv.2.le hn hs ht hst
end P21481

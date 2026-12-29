import P21481.ShortSpace
import P21481.StoppingHeight
import P21481.PairedCoordinates
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)


structure FiberStop (M : ℝ) (n : ℕ) where
  v : ℝ
  e : E
  height : 2 < v
  short : e ∈ shortSpace (q.p n).v q.k
  unit : ‖e‖ = 1
  contact : q.L n (q.a n + M • e) ∈ sectionAt (closedBall (0:E) q.R) u (q.t n*v)
  bound : ∀ w ∈ shortSpace (q.p n).v q.k,
    q.L n (q.a n + w) ∈ sectionAt (closedBall (0:E) q.R) u (q.t n*v) → ‖w‖ ≤ M
  minimal : ∀ h ≥ (1:ℝ), ∀ w ∈ shortSpace (q.p n).v q.k, M ≤ ‖w‖ →
    q.L n (q.a n + w) ∈ sectionAt (closedBall (0:E) q.R) u (q.t n*h) → v ≤ h

theorem fiber_stop_exists {M : ℝ} (hM : 3*(d:ℝ) < M)
    (hn : ∀ x ∈ closedBall (0:E) q.R, 0 ≤ u x) (n : ℕ) : Nonempty (FiberStop q M n) := by
  obtain ⟨T,_,hp,_⟩ := paired_coordinates (q.L n) (q.heights n).1 one_pos
  let Q := T ⁻¹' closedBall (0:E) q.R
  let U := fun z => u (T z) / q.t n
  have hsec (v : ℝ) : sectionAt Q U v =
      (q.L n) ⁻¹' sectionAt (closedBall (0:E) q.R) u (q.t n*v) :=
    sectionAt_coord_change T (q.L n) (q.heights n).1 hp _ _ v
  have h1 := hsec 1
  rw [mul_one] at h1
  have hk : IsCompact Q := T.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)
  let j : Fin d := ⟨q.k,q.rankLt⟩
  have hf := short_axis_mem (q.p n).v (show q.k ≤ j.val from le_rfl)
  have ha : q.a n ∈ sectionAt Q U 1 := h1.symm ▸
    q.innerBall n (mem_closedBall_self zero_le_one)
  have ho : sectionAt Q U 1 ⊆ closedBall (q.a n) (d:ℝ) := by rw [h1]; exact q.outerBall n
  obtain ⟨v,e,hv,he,he1,hmem,hb,hmin⟩ := stopping_height (D:=Q) (u:=U) (shortSpace (q.p n).v q.k)
    ⟨_,hf,(q.p n).v.norm_eq_one j⟩ hk (fun x hx => div_nonneg (hn _ hx) (q.heights n).1.le)
    ha (q.center n) hM ho
  simp_rw [hsec] at hmem hb hmin
  exact ⟨⟨v,e,hv,he,he1,hmem,hb,hmin⟩⟩
end P21481

import P21481.StoppingLimit
import P21481.ConeWall
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- The physical images of balls of any fixed multiple of the stopping
height eventually lie in the comparison ball, uniformly in paired maps. -/
theorem stopping_domain (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (q : SectionBlowup u d) (hD : closedBall (0:E) q.R ⊆ D)
    {M : ℝ} (hM : 0 < M) (s : ∀ n, FiberStop q M n) (C : ℝ) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E, (∀ x y, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      T '' closedBall (0:E) (C*(s n).v) ⊆ ball (0:E) R := by
  let j : Fin d := ⟨d-1,by have := NeZero.pos d; omega⟩
  have hj : q.k ≤ j.val := Nat.le_sub_one_of_lt q.rankLt
  have h := (stopping_height_limit ho hc hu hn hma q hD hj hM s).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hr)] with n hlt
  intro T hp
  rintro _ ⟨x,hx,rfl⟩
  let p := q.p n
  have ht := (q.heights n).1
  have ha (i : Fin d) : |q.t n / p.l i| ≤ q.t n / p.l j := by
    rw [abs_of_pos (div_pos ht (p.pos i))]
    exact div_le_div_of_nonneg_left ht.le (p.pos j)
      (p.order (show i.val ≤ d-1 by omega))
  have hb := axis_norm_le (A:=T.toLinearMap) (v:=p.v) (w:=p.w)
    (l:=fun i => q.t n / p.l i) (axis_rank p hp) (div_pos ht (p.pos j)).le ha x
  rw [mem_closedBall,dist_zero_right] at hx
  rw [mem_ball,dist_zero_right]
  apply (hb.trans (mul_le_mul_of_nonneg_left hx (div_pos ht (p.pos j)).le)).trans_lt
  change q.t n / p.l j * (C*(s n).v) < R
  rw [show q.t n / p.l j * (C*(s n).v) = C * (q.t n * (s n).v / p.l j) by ring]
  exact hlt

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cone_images (T S : E ≃ₗ[ℝ] E) {b v R : ℝ} {e : E}
    (hb : T '' closedBall (0:E) v ⊆ ball (0:E) R)
    (hs : ∀ x ∈ closedCone b v e, ‖T (S x)‖ ≤ ‖T x‖) :
    T '' closedCone b v e ⊆ ball (0:E) R ∧
    T '' (S '' closedCone b v e) ⊆ ball (0:E) R := by
  have h : T '' closedCone b v e ⊆ ball (0:E) R := by
    apply Subset.trans _ hb
    apply image_mono
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact hx.1.trans hx.2
  refine ⟨h,?_⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have he := h ⟨x,hx,rfl⟩
  rw [mem_ball,dist_zero_right] at he ⊢
  exact (hs x hx).trans_lt he
end P21481

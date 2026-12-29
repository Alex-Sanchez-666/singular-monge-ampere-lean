import P21481.BlowupLimits
import P21481.AxisNorm
import P21481.Sections
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)

theorem long_uniform_ratio :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ i : Fin d, i.val < q.k →
      b * (q.p n).l 0 ≤ (q.p n).l i := by
  have hk := q.rankPos
  have hd := q.rankLt
  let j : Fin d := ⟨q.k-1,by omega⟩
  have hj := q.long j (by change q.k-1 < q.k; omega)
  refine ⟨q.ratio j / 2,half_pos hj,?_⟩
  filter_upwards [(q.limits j).eventually (lt_mem_nhds (half_lt_self hj))] with n hn
  intro i hi
  have hij : i ≤ j := by change i.val ≤ q.k-1; omega
  exact ((le_div_iff₀ ((q.p n).pos 0)).mp (le_of_lt hn)).trans ((q.p n).order hij)

/-- Long coordinates in the dilated section, with one constant for all heights. -/
theorem long_section_bound (hu : ContinuousOn u (closedBall (0:E) q.R))
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v → ∀ᶠ n in atTop,
      ∀ y ∈ (q.L n) ⁻¹' sectionAt (closedBall (0:E) q.R) u (v*q.t n),
      ∀ i : Fin d, i.val < q.k → |⟪(q.p n).v i,y⟫| ≤ C * v^(1/((d+1:ℕ):ℝ)) := by
  obtain ⟨b,hb,he⟩ := long_uniform_ratio q
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨2*d/b,by positivity,?_⟩
  intro v hv
  filter_upwards [he,eventually_dilated_diam q hv] with n hr hd
  intro y hy i hi
  have ht := mul_nonneg (zero_le_one.trans hv) (q.heights n).1.le
  have hz : (0:E) ∈ sectionAt (closedBall (0:E) q.R) u (v*q.t n) := by
    intro z h
    rw [inner_zero_left]
    exact (sub_nonpos.mpr (hn z h)).trans ht
  have hk := sectionAt_isCompact q.radius ht (Subset.refl _) hu
  have hdist := dist_le_diam_of_mem hk.isBounded (show q.L n y ∈ _ from hy) hz
  rw [dist_zero_right] at hdist
  let p := q.p n
  have ha := axis_component (A:=(q.L n).toLinearMap) (v:=p.v) (w:=p.w) (l:=p.l) p.forward y i
  apply le_of_mul_le_mul_left _ (mul_pos hb (p.pos 0))
  calc
    _ ≤ p.l i * |⟪p.v i,y⟫| := mul_le_mul_of_nonneg_right (hr i hi) (abs_nonneg _)
    _ = |⟪p.w i,(q.L n).toLinearMap y⟫| := by rw [ha,abs_mul,abs_of_pos (p.pos i)]
    _ ≤ ‖q.L n y‖ := (abs_real_inner_le_norm _ _).trans (by rw [p.w.norm_eq_one,one_mul]; exact le_rfl)
    _ ≤ _ := hdist.trans hd
    _ ≤ v^(1/((d+1:ℕ):ℝ)) * (2*d*p.l 0) :=
      mul_le_mul_of_nonneg_left (q.diamUpper n) (Real.rpow_nonneg (zero_le_one.trans hv) _)
    _ = _ := by field_simp
end P21481

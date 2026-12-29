import P21481.ShortSpace
import P21481.AxisNorm
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)

theorem long_components_small {j : Fin d} (hj : q.k ≤ j.val) (c : E) :
    ∀ᶠ n in atTop, ∀ i : Fin d, i.val < q.k →
      |⟪(q.p n).v i,(q.L n).symm ((q.p n).l j • c)⟫| ≤ 1 := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i.val < q.k
  · have ht : Tendsto (fun n => ((q.p n).l j / (q.p n).l i) * ‖c‖) atTop (𝓝 0) := by
      simpa using (q.gap i j hi hj).mul_const ‖c‖
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    intro _
    let p := q.p n
    have he := axis_component (A:=(q.L n).symm.toLinearMap) (v:=p.w) (w:=p.v)
      (l:=fun i => (p.l i)⁻¹) (axis_inverse p) c i
    rw [map_smul,real_inner_smul_right]
    change |p.l j * ⟪p.v i,(q.L n).symm.toLinearMap c⟫| ≤ 1
    rw [he,← mul_assoc,← div_eq_mul_inv,abs_mul,abs_of_pos (div_pos (p.pos j) (p.pos i))]
    apply le_trans _ (le_of_lt hn)
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (by rw [p.w.norm_eq_one,one_mul]))
      (div_pos (p.pos j) (p.pos i)).le
  exact Eventually.of_forall fun _ h => (hi h).elim
end P21481

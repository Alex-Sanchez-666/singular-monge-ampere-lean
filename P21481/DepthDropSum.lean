import P21481.ChordDropSum
import P21481.ChordMin
import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def depthDrop (f : E → ℝ) (h x : E) : ℝ≥0∞ := ENNReal.ofReal (f x - f (x+h))

theorem depth_drop_sum {f : E → ℝ} {v R : ℝ}
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ v) (hc : ∀ t, Convex ℝ {x | t ≤ f x})
    (hs : ∀ x, R < ‖x‖ → f x = 0) {n : ℕ} {h : E} (hh : n * ‖h‖ ≤ 1) (x : E) :
    (∑ i ∈ Finset.range n, depthDrop f h (x + (i:ℝ) • h)) ≤
      (closedBall (0:E) (R+1)).indicator (fun _ => ENNReal.ofReal v) x := by
  by_cases hx : x ∈ closedBall (0:E) (R+1)
  · rw [indicator_of_mem hx]
    have H := chord_drop_sum (fun i => f (x + (i:ℝ) • h)) (fun _ => (hb _).1)
      (fun _ => (hb _).2) (fun _ _ _ hi hj => chord_min hc x h hi hj) n
    simpa only [depthDrop,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc] using H
  rw [indicator_of_notMem hx]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hi).le
  have hle : ‖(i:ℝ) • h‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hi' (norm_nonneg _)).trans hh
  have ht : R < ‖x + (i:ℝ) • h‖ := by
    rw [mem_closedBall_zero_iff] at hx
    linarith [show ‖x‖ ≤ ‖x + (i:ℝ) • h‖ + ‖(i:ℝ) • h‖ by
      simpa using norm_sub_le (x + (i:ℝ) • h) ((i:ℝ) • h)]
  rw [depthDrop,hs _ ht]
  exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (hb _).1)

end P21481

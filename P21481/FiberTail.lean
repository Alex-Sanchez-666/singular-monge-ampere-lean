import P21481.TubeSupport
import P21481.ShortTail
open scoped Pointwise
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

theorem fiber_tail (v : OrthonormalBasis (Fin d) ℝ E) {w x : E}
    (hw : w ∈ shortSpace v k) {B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hd : 0 < (d:ℝ)) (hw' : ‖w‖ ≤ B) (hx : ‖x‖ < r) (hh : 1 < ⟪w,x⟫) :
    x ∈ r • shortTail v k (1/(r*d*B)) := by
  let z := r⁻¹ • x
  have hz : ‖z‖ < 1 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_lt_iff₀ hr,mul_one]
    exact hx
  have he : r • z = x := smul_inv_smul₀ hr.ne' x
  refine mem_smul_set.mpr ⟨z,⟨hz,?_⟩,he⟩
  by_contra! H
  have h := tube_support v k (le_refl 0) hB.le
    (show 0 ≤ 1/(r*d*B) by positivity) hz.le hw' H
    (fun i hi => by rw [hw i hi,abs_zero])
  rw [← he,real_inner_smul_right,real_inner_comm] at hh
  have ht := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hr.le
  rw [show r*(d*(0+1/(r*d*B)*B)) = 1 by field_simp; simp] at ht
  exact (not_lt_of_ge ht) hh
end P21481

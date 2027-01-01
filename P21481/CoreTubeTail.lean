import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NeZero d] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem core_tube_tail (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (hd : 0 < (d:ℝ)) {x z : E}
    (hz : ‖z‖ ≤ B) (hx : ‖x‖ < r) (hin : 1/2 < ⟪z,x⟫)
    (hl : ∀ i : Fin d, i.val < k → |⟪v i,z⟫| ≤ 1/(4*r*d)) :
    x ∈ r • shortTail v k (1/(4*r*d*B)) := by
  let y := r⁻¹ • x
  have hy : ‖y‖ < 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_lt_iff₀ hr,mul_one]
    exact hx
  have he : r • y = x := smul_inv_smul₀ hr.ne' x
  refine mem_smul_set.mpr ⟨y,⟨hy,?_⟩,he⟩
  by_contra! H
  have h := tube_support v k (by positivity : 0 ≤ 1/(4*r*d)) hB.le
    (by positivity : 0 ≤ 1/(4*r*d*B)) hy.le hz H hl
  rw [← he,real_inner_smul_right,real_inner_comm] at hin
  have ht := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hr.le
  rw [show r*(d*(1/(4*r*d)+1/(4*r*d*B)*B)) = 1/2 by field_simp; ring] at ht
  exact hin.not_ge ht

end P21481

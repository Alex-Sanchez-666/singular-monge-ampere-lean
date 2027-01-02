import P21481.C2HessianForm
import P21481.SecondOrderRemainder
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}

omit [FiniteDimensional ℝ E] in
theorem bl_second_point (hf : ContDiff ℝ 2 F) (x v : E) :
    ∃ y, ‖y-x‖ ≤ ‖v‖ ∧ F (x+v) - F x - fderiv ℝ F x v = lineSecond F y v / 2 := by
  let z := fun t : ℝ => x+(t-1) • v
  have hz (t : ℝ) : HasDerivAt z v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const 1).smul_const v).const_add x
  have hd (t : ℝ) : HasDerivAt (fun s => F (z s)) (fderiv ℝ F (z t) v) t :=
    ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt_of_eq t (hz t) rfl
  have hh (t : ℝ) : HasDerivAt (fun s => fderiv ℝ F (z s) v) (lineSecond F (z t) v) t := by
    have h := ((hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) (z t)).hasFDerivAt
    simpa [lineSecond,Function.comp_def] using
      ((h.comp_hasDerivAt_of_eq t (hz t) rfl).clm_apply (hasDerivAt_const t v))
  obtain ⟨t,ht,he⟩ := second_order_remainder (x:=1) (y:=2) one_pos (by norm_num)
    (fun s _ => hd s) (fun s _ => hh s)
  refine ⟨z t,?_,?_⟩
  · norm_num [min_def,max_def] at ht
    unfold z
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ t-1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h1 : z 1 = x := by simp [z]
  have h2 : z 2 = x+v := by norm_num [z]
  norm_num [h1,h2] at he
  exact he

omit [FiniteDimensional ℝ E] in
theorem bl_second_pair (hf : ContDiff ℝ 2 F) (x v : E) :
    ∃ y z, ‖y-x‖ ≤ ‖v‖ ∧ ‖z-x‖ ≤ ‖v‖ ∧
      F (x+v) + F (x-v) - 2*F x = (lineSecond F y v + lineSecond F z v)/2 := by
  obtain ⟨y,hy,he⟩ := bl_second_point hf x v
  obtain ⟨z,hz,he'⟩ := bl_second_point hf x (-v)
  rw [norm_neg] at hz
  rw [show lineSecond F z (-v) = lineSecond F z v by simp [lineSecond],
    ← sub_eq_add_neg,map_neg] at he'
  exact ⟨y,z,hy,hz,by linarith⟩
end P21481

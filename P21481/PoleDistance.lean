import P21481.ShortTail
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

omit [FiniteDimensional ℝ E] in
theorem pole_distance (w : OrthonormalBasis (Fin d) ℝ E) {x : E} {b : ℝ}
    (hb : 0 ≤ b) (hx : ‖x‖ < 1) (ht : x ∉ shortTail w 1 b) :
    ‖x - ⟪w 0,x⟫ • w 0‖ ≤ d*b := by
  let f := fun i => ⟪w i,x⟫ • w i
  let g := fun i : Fin d => if i = 0 then f i else 0
  have he : x - ⟪w 0,x⟫ • w 0 = ∑ i, (f i - g i) := by
    rw [Finset.sum_sub_distrib,show (∑ i, f i) = x from w.sum_repr' x]
    simp [g,f]
  rw [he]
  apply (norm_sum_le _ _).trans
  have h : ∀ i, ‖f i - g i‖ ≤ b := by
    intro i
    by_cases hi : i = 0
    · simpa [g,hi] using hb
    have hj : 1 ≤ i.val := by
      by_contra! hn
      exact hi (Fin.ext (show i.val = 0 by omega))
    simp only [g,ite_eq_right hi,sub_zero,f,norm_smul,Real.norm_eq_abs,w.norm_eq_one,mul_one]
    exact le_of_not_gt fun h => ht ⟨hx,i,hj,h⟩
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq (by simp)
end P21481

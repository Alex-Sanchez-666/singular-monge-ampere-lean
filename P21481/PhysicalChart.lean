import P21481.PhysicalLimit
import P21481.CompactFamilyFillsLongSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

def PhysicalChart (f : E → ℝ) (t : ℝ) (A : C(Ioi (0:ℝ), NonemptyCompacts E)) : Prop :=
  0 < t ∧ (∀ z, 0 ≤ f z) ∧ (∀ r > 0, 0 < diam (sectionAt univ f r)) ∧
  ∀ v, (A v : Set E) = (diam (sectionAt univ f t))⁻¹ • sectionAt univ f (t*v.val)

omit [FiniteDimensional ℝ E] in
theorem chart_normalized_section {f : E → ℝ} {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (v : ℝ) :
    sectionAt univ (fun x => f ((t/a) • x)/t) v = a⁻¹ • sectionAt univ f (t*v) := by
  ext y
  constructor
  · intro hy
    refine ⟨a • y,?_,inv_smul_smul₀ ha.ne' y⟩
    intro z _
    have hh := hy ((a/t) • z) (mem_univ _)
    dsimp only at hh
    rw [smul_smul,show t/a*(a/t) = 1 by field_simp,one_smul,
      real_inner_smul_right] at hh
    rw [real_inner_smul_left]
    field_simp at hh
    linarith
  rintro ⟨p,hp,rfl⟩ x _
  have hh := hp ((t/a) • x) (mem_univ _)
  rw [real_inner_smul_right] at hh
  rw [real_inner_smul_left]
  field_simp at hh ⊢
  linarith

omit [FiniteDimensional ℝ E] in
theorem chart_normalized_potential {f : E → ℝ} {t : ℝ}
    (ht : 0 < t) (hn : ∀ z, 0 ≤ f z) (hd : ∀ r > 0, 0 < diam (sectionAt univ f r)) :
    ∃ g : E → ℝ, (∀ z, 0 ≤ g z) ∧ sectionAt univ g 1 ⊆ closedBall (0:E) 1 ∧
      ∀ v : ℝ, sectionAt univ g v = (diam (sectionAt univ f t))⁻¹ • sectionAt univ f (t*v) := by
  let a := diam (sectionAt univ f t)
  have ha : 0 < a := hd _ ht
  refine ⟨fun x => f ((t/a) • x)/t,fun x => div_nonneg (hn _) ht.le,?_,
    chart_normalized_section ht ha⟩
  rw [chart_normalized_section ht ha,mul_one]
  have hz : (0:E) ∈ sectionAt univ f t := by
    intro z _
    rw [inner_zero_left]
    linarith [hn z]
  have hb : Bornology.IsBounded (sectionAt univ f t) := by
    by_contra h
    exact ha.ne' (Metric.diam_eq_zero_of_unbounded h)
  rintro _ ⟨z,hz',rfl⟩
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  have hu : ‖z‖ ≤ a := by simpa using dist_le_diam_of_mem hb hz' hz
  exact (mul_le_mul_of_nonneg_left hu (inv_pos.mpr ha).le).trans_eq (inv_mul_cancel₀ ha.ne')

end P21481

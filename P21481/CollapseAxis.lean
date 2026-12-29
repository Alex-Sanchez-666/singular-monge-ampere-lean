import P21481.BoundaryNormal
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

structure CollapseAxis (N : Set E) (p n : E) : Prop where
  closed : IsClosed N
  zero : (0:E) ∈ N
  add : ∀ {x y}, x ∈ N → y ∈ N → x+y ∈ N
  scale : ∀ {r : ℝ} {x}, 0 ≤ r → x ∈ N → r • x ∈ N
  axis : n ∈ N
  unit : ‖n‖ = 1
  pos : ∀ {x}, x ∈ N → x ≠ 0 → 0 < ⟪p,x⟫

theorem normal_collapse_axis [FiniteDimensional ℝ E] (ho : IsOpen X) (hc : Convex ℝ X)
    (hm : m ∈ frontier X) : ∃ p n, CollapseAxis (outerNormals X m) p n := by
  rw [frontier,ho.interior_eq] at hm
  have hne : X.Nonempty := by
    by_contra h
    have hh := hm.1
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hh
    exact hh
  obtain ⟨z,hz⟩ := hne
  obtain ⟨v,hv,hv'⟩ := boundary_normal ho hc ⟨z,hz⟩ hm.2
  have hscale {t : ℝ} {x : E} (ht : 0 ≤ t) (hx : x ∈ outerNormals X m) :
      t • x ∈ outerNormals X m := by
    intro y hy
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hx y hy)
  refine ⟨-(z-m),‖v‖⁻¹ • v,?_,?_,?_,@hscale,hscale (by positivity) hv,?_,?_⟩
  · simp only [outerNormals,ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · intro y _
    simp
  · intro x y hx hy w hw
    rw [inner_add_left]
    exact add_nonpos (hx w hw) (hy w hw)
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  intro x hx hne'
  rw [inner_neg_left]
  exact neg_pos.mpr (strict_inward ho hz hx hne')
end P21481

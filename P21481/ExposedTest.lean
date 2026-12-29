import P21481.PolarInterior
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ExposesAt (Z : Set E) (x p : E) : Prop :=
  ∀ z ∈ Z, z ≠ x → ⟪p,z-x⟫ < 0

/-- The gradient exposes a maximum of a positive quadratic perturbation. -/
theorem quadratic_exposes {Z : Set E} {x p : E} {a : ℝ} (ha : 0 < a)
    (hm : ∀ z ∈ Z, ⟪p,z⟫ + a*‖z‖^2 ≤ ⟪p,x⟫ + a*‖x‖^2) :
    ExposesAt Z x (p + (2*a) • x) := by
  intro z hz hne
  have hn : 0 < ‖z-x‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm x z] at hn
  rw [inner_add_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq]
  linarith [hm z hz, mul_pos ha hn]

theorem bound_of_exposed {Z : Set E} (hk : IsCompact Z) {p : E} {b : ℝ}
    (h : ∀ x ∈ Z, ∀ q, ExposesAt Z x q → ⟪p,x⟫ ≤ b) :
    ∀ x ∈ Z, ⟪p,x⟫ ≤ b := by
  intro x hx
  by_contra! hp
  obtain ⟨M,hM,hb⟩ := hk.isBounded.exists_pos_norm_le
  let a := (⟪p,x⟫ - b) / (2*M^2)
  have ha : 0 < a := div_pos (sub_pos.mpr hp) (by positivity)
  let F := fun z => ⟪p,z⟫ + a*‖z‖^2
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn ⟨x,hx⟩ hF.continuousOn
  have hex := quadratic_exposes (x:=z) (p:=p) (Z:=Z) ha (fun _ hw => hmax hw)
  have hz' := h z hz _ hex
  have hle : a * ‖z‖^2 ≤ a * M^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (hb z hz) 2) ha.le
  have he : a * (2*M^2) = ⟪p,x⟫ - b := div_mul_cancel₀ _ (by positivity)
  have hh : ⟪p,x⟫ + a*‖x‖^2 ≤ ⟪p,z⟫ + a*‖z‖^2 := hmax hx
  linarith [mul_nonneg ha.le (sq_nonneg ‖x‖)]
end P21481

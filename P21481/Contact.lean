import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The final tube comparison for contact dimension

This module formalizes the final comparison in section `contact.tex` of
arXiv:2612.45031. The geometric construction of the tube, the subgradient volume
bounds, and the decay of its longitudinal slopes are separate obligations.
-/

open Filter
open scoped Topology

namespace P21481

/-- If the tube dimension is at least the excluded threshold, a single
two-sided volume comparison gives a positive lower bound on the error. -/
theorem tube_comparison_error_lower_bound
    {d j : ℕ} {R ε V c C : ℝ}
    (hR : 1 ≤ R) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hd : d - 1 ≤ 2 * j)
    (hlower : c * R ^ j / R ^ (d - 1) ≤ V)
    (hupper : V ≤ C * (ε / R) ^ j) :
    c ≤ C * ε ^ j := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hdiv : c * R ^ j / R ^ (d - 1) ≤ C * ε ^ j / R ^ j := by
    simpa only [div_pow, mul_div_assoc] using hlower.trans hupper
  have hcross := (div_le_div_iff₀ (pow_pos hRpos (d - 1))
    (pow_pos hRpos j)).mp hdiv
  have hexp : d - 1 ≤ j + j := by omega
  have hp : R ^ (d - 1) ≤ R ^ (j + j) := pow_le_pow_right₀ hR hexp
  have hmul : c * R ^ (j + j) ≤ (C * ε ^ j) * R ^ (j + j) := by
    calc
      c * R ^ (j + j) ≤ (C * ε ^ j) * R ^ (d - 1) := by
        simpa only [pow_add, mul_assoc] using hcross
      _ ≤ (C * ε ^ j) * R ^ (j + j) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hC (pow_nonneg hε _))
  exact le_of_mul_le_mul_right hmul (pow_pos hRpos (j + j))

/-- The final step of the contact-dimension argument, including exclusion
of the critical case `2*j = d-1`. All geometric input is explicit.

The radius need only eventually exceed one. A sequence tending to infinity
is one way to obtain that condition. -/
theorem contact_dimension_of_tube_comparison
    {d j : ℕ} (hj : 0 < j) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {R ε V : ℕ → ℝ}
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hbounds : ∀ᶠ n in atTop,
      1 ≤ R n ∧ 0 ≤ ε n ∧
      c * R n ^ j / R n ^ (d - 1) ≤ V n ∧
      V n ≤ C * (ε n / R n) ^ j) :
    2 * j < d - 1 := by
  by_contra h
  have hd : d - 1 ≤ 2 * j := by omega
  have hlower : ∀ᶠ n in atTop, c ≤ C * ε n ^ j := by
    filter_upwards [hbounds] with n hn
    exact tube_comparison_error_lower_bound hn.1 hn.2.1 hC hd
      hn.2.2.1 hn.2.2.2
  have hlim : Tendsto (fun n => C * ε n ^ j) atTop (𝓝 0) := by
    simpa [Nat.ne_of_gt hj] using (hεlim.pow j).const_mul C
  have : c ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim hlower
  exact (not_le_of_gt hc) this

open scoped RealInnerProductSpace

section SupportingRays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A supporting slope pairs nonpositively with every ray on which the
potential vanishes. No limiting subgradient assertion is needed. -/
theorem supporting_slope_zero_ray
    {u : E → ℝ} {x y v : E}
    (hsupport : ∀ z, u x + ⟪y, z - x⟫ ≤ u z)
    (hray : ∀ t : ℝ, 0 ≤ t → u (t • v) = 0) :
    ⟪y, v⟫ ≤ 0 := by
  by_contra h
  have ha : 0 < ⟪y, v⟫ := lt_of_not_ge h
  let t : ℝ := (|u x - ⟪y, x⟫| + 1) / ⟪y, v⟫
  have ht : 0 ≤ t := le_of_lt (div_pos (by positivity) ha)
  have htest := hsupport (t • v)
  rw [hray t ht, inner_sub_right, inner_smul_right] at htest
  have heq : t * ⟪y, v⟫ = |u x - ⟪y, x⟫| + 1 :=
    div_mul_cancel₀ _ (ne_of_gt ha)
  have habs := neg_abs_le (u x - ⟪y, x⟫)
  linarith

/-- Equation (disk-test). A disk in a zero cone constrains the projection
of every supporting slope onto the disk's linear subspace. -/
theorem supporting_slope_zero_cone_disk
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {u : E → ℝ} {x y θ : E} {c : ℝ} (hc : 0 ≤ c)
    (hsupport : ∀ z, u x + ⟪y, z - x⟫ ≤ u z)
    (hray : ∀ v : K, ‖v‖ ≤ c → ∀ t : ℝ, 0 ≤ t →
      u (t • (θ + (v : E))) = 0) :
    c * ‖K.orthogonalProjectionOnto y‖ ≤ -⟪y, θ⟫ := by
  let p := K.orthogonalProjectionOnto y
  by_cases hp : p = 0
  · have ht := supporting_slope_zero_ray hsupport (hray 0 (by simpa using hc))
    simp only [Submodule.coe_zero, add_zero] at ht
    change c * ‖p‖ ≤ _
    rw [hp, norm_zero, mul_zero]
    linarith
  · have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    let v : K := (c / ‖p‖) • p
    have hv : ‖v‖ ≤ c := by
      change ‖(c / ‖p‖) • p‖ ≤ c
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hc (norm_nonneg p)), div_mul_cancel₀ _ hpn]
    have ht := supporting_slope_zero_ray hsupport (hray v hv)
    have hi : ⟪y, (v : E)⟫ = c * ‖p‖ := by
      change ⟪y, ((c / ‖p‖) • (p : E))⟫ = _
      rw [inner_smul_right, ← K.inner_orthogonalProjectionOnto_eq_of_mem_right p y]
      change (c / ‖p‖) * ⟪p, p⟫ = _
      rw [real_inner_self_eq_norm_sq]
      field_simp
    rw [inner_add_right, hi] at ht
    change c * ‖p‖ ≤ _
    linarith

/-- The transverse tube bound in the contact-dimension proof follows
directly by convexity between a transverse point and a zero ray. -/
theorem convex_zero_ray_transverse_bound
    {u : E → ℝ} (hu : ConvexOn ℝ Set.univ u) {θ z : E}
    (hray : ∀ t : ℝ, 0 ≤ t → u (t • θ) = 0)
    {h : ℝ} (hh : 0 ≤ h) :
    u (z + h • θ) ≤ u ((2 : ℝ) • z) / 2 := by
  have hmid := hu.2
    (Set.mem_univ ((2 : ℝ) • z)) (Set.mem_univ ((2 * h) • θ))
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  rw [hray (2 * h) (by positivity)] at hmid
  have heq : (1 / 2 : ℝ) • ((2 : ℝ) • z) +
      (1 / 2 : ℝ) • ((2 * h) • θ) = z + h • θ := by
    module
  rw [heq] at hmid
  simpa [div_eq_mul_inv, mul_comm] using hmid

end SupportingRays

end P21481

import P21481.Local

open Set Metric
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sectionAt_mono {D : Set E} {u : E → ℝ} {s t : ℝ} (hst : s ≤ t) :
    sectionAt D u s ⊆ sectionAt D u t :=
  fun _ hy z hz => (hy z hz).trans hst

theorem sectionAt_zero {D : Set E} {u : E → ℝ} (hu : u 0 = 0) :
    sectionAt D u 0 = slopes D u 0 := by
  ext y
  simp only [sectionAt, slopes, mem_ofPred_eq, sub_zero, hu, zero_add]
  exact forall_congr' fun z => forall_congr' fun _ => sub_nonpos

theorem sectionAt_isClosed (D : Set E) (u : E → ℝ) (t : ℝ) :
    IsClosed (sectionAt D u t) := by
  have h (z : E) : IsClosed {y : E | ⟪y,z⟫ - u z ≤ t} :=
    isClosed_le ((continuous_id.inner continuous_const).sub continuous_const) continuous_const
  convert isClosed_biInter (fun z (_ : z ∈ D) => h z) using 1
  ext y
  simp [sectionAt]

theorem sectionAt_convex (D : Set E) (u : E → ℝ) (t : ℝ) :
    Convex ℝ (sectionAt D u t) := by
  intro y hy z hz a b ha hb hab w hw
  have hy' := mul_le_mul_of_nonneg_left (hy w hw) ha
  have hz' := mul_le_mul_of_nonneg_left (hz w hw) hb
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have he : a * (⟪y,w⟫ - u w) + b * (⟪z,w⟫ - u w) =
      a * ⟪y,w⟫ + b * ⟪z,w⟫ - u w := by
    calc
      _ = a * ⟪y,w⟫ + b * ⟪z,w⟫ - (a+b)*u w := by ring
      _ = _ := by rw [hab, one_mul]
  have het : a*t+b*t=t := by rw [← add_mul, hab, one_mul]
  linarith

theorem closedBall_subset_sectionAt {D : Set E} {u : E → ℝ} {t : ℝ}
    (hD : D ⊆ closedBall (0:E) 1) (hu : ∀ z ∈ D, 0 ≤ u z) (_ht : 0 ≤ t) :
    closedBall (0:E) t ⊆ sectionAt D u t := by
  intro y hy z hz
  have hyn : ‖y‖ ≤ t := by simpa using hy
  have hzn : ‖z‖ ≤ 1 := by simpa using hD hz
  have hi := real_inner_le_norm y z
  have hp := mul_le_mul_of_nonneg_left hzn (norm_nonneg y)
  linarith [hu z hz]

/-- Convex scaling of sublevels around the origin. -/
theorem sectionAt_subset_smul {D : Set E} {u : E → ℝ} {t v : ℝ}
    (hu : ∀ z ∈ D, 0 ≤ u z) (hv : 1 ≤ v) :
    sectionAt D u (v*t) ⊆ v • sectionAt D u t := by
  have hv0 : 0 < v := by linarith
  intro y hy
  apply mem_smul_set.mpr
  refine ⟨v⁻¹ • y, ?_, by simp [smul_smul, hv0.ne']⟩
  intro z hz
  have hh := hy z hz
  have hz0 := hu z hz
  simp only [inner_smul_left, RCLike.conj_to_real]
  apply (mul_le_mul_iff_right₀ hv0).mp
  have he : v*(v⁻¹*⟪y,z⟫ - u z) = ⟪y,z⟫ - v*u z := by
    field_simp
  rw [he]
  nlinarith

theorem sectionAt_norm_le {D : Set E} {u : E → ℝ} {r M t : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hD : closedBall (0:E) r ⊆ D)
    (hu : ∀ z ∈ closedBall (0:E) r, u z ≤ M) {y : E}
    (hy : y ∈ sectionAt D u t) : ‖y‖ ≤ (M+t)/r := by
  by_cases hy0 : y = 0
  · simp only [hy0, norm_zero]
    positivity
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let z := (r/‖y‖) • y
  have hz : z ∈ closedBall (0:E) r := by
    simp only [z, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hn)]
    exact le_of_eq (div_mul_cancel₀ r hn.ne')
  have hi : ⟪y,z⟫ = r*‖y‖ := by
    simp only [z, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hh := hy z (hD hz)
  rw [hi] at hh
  apply (le_div_iff₀ hr).mpr
  nlinarith [hu z hz]

/-- Compactness follows by testing on one fixed rank sphere. -/
theorem sectionAt_isCompact [ProperSpace E] {D : Set E} {u : E → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (hD : closedBall (0:E) r ⊆ D)
    (hu : ContinuousOn u (closedBall (0:E) r)) :
    IsCompact (sectionAt D u t) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:E) r).bddAbove_image hu
  apply (isCompact_closedBall (0:E) ((max M 0+t)/r)).of_isClosed_subset
    (sectionAt_isClosed D u t)
  intro y hy
  have hb := sectionAt_norm_le hr (le_max_right M 0) ht hD
    (fun z hz => (hM (mem_image_of_mem u hz)).trans (le_max_left M 0)) hy
  simpa using hb

/-- Two shifts of a dual section force inverse ranks into a thin slab. -/
theorem slab_bound_of_section_shifts {D : Set E} {u : E → ℝ}
    {x w e : E} {t ρ : ℝ} (hρ : 0 < ρ) (h0 : (0:E) ∈ D) (hu0 : u 0 = 0)
    (hx : x ∈ D) (hw : w ∈ slopes D u x)
    (hp : w + (ρ/2) • e ∈ sectionAt D u t)
    (hm : w - (ρ/2) • e ∈ sectionAt D u t) :
    |⟪e,x⟫| ≤ 2*t/ρ := by
  have hp' := hp x hx
  have hm' := hm x hx
  have hw' := hw 0 h0
  simp only [zero_sub, inner_neg_right, hu0] at hw'
  simp only [inner_add_left, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real] at hp' hm'
  apply (le_div_iff₀ hρ).mpr
  have hlo : -(2*t) ≤ ⟪e,x⟫*ρ := by nlinarith
  have hhi : ⟪e,x⟫*ρ ≤ 2*t := by nlinarith
  have hab := abs_le.mpr ⟨hlo,hhi⟩
  simpa [abs_mul, abs_of_pos hρ] using hab

/-- A segment of minima provides the two shifted points used in the slab estimate. -/
theorem sectionAt_midpoint_shift {D : Set E} {u : E → ℝ} {y z e : E} {t ρ : ℝ}
    (hy : y ∈ sectionAt D u t) (hz : z + ρ • e ∈ sectionAt D u 0) :
    (1/2:ℝ) • (y+z) + (ρ/2) • e ∈ sectionAt D u (t/2) := by
  intro x hx
  have hy' := hy x hx
  have hz' := hz x hx
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at *
  linarith
end P21481

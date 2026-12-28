import P21481.Local

open scoped RealInnerProductSpace
open Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rescale a hypothetical large slope into the last controlled section.
No convergence or separate local boundedness of slopes is needed. -/
theorem height_cutoff {D : Set E} {u : E → ℝ} {x y : E} {T M : ℝ}
    (hu : ∀ z ∈ D, 0 ≤ u z) (hx : x ∈ D) (hy : y ∈ slopes D u x)
    (hT : 0 < T) (bound : ∀ p ∈ sectionAt D u T, ‖p‖ ≤ M)
    (small : ‖x‖ * M < T) : ‖x‖ * ‖y‖ ≤ T := by
  by_contra! h
  let a := T / (‖x‖ * ‖y‖)
  have hp := hT.trans h
  have ha : 0 ≤ a := (div_pos hT hp).le
  have ha1 : a ≤ 1 := (div_le_one hp).mpr h.le
  have he : a * (‖x‖ * ‖y‖) = T := div_mul_cancel₀ _ hp.ne'
  have hm : a • y ∈ sectionAt D u T := by
    intro z hz
    rw [real_inner_smul_left]
    have hs : ⟪y,z⟫ - u z ≤ ‖x‖ * ‖y‖ := slope_mem_section hy (hu x hx) z hz
    nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_right ha1 (hu z hz)]
  have hb := bound _ hm
  rw [norm_smul, Real.norm_of_nonneg ha] at hb
  nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg x)]

theorem rates_near_zero {D : Set E} {u : E → ℝ} {d : ℕ} (hd : 0 < d)
    {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T)
    (sections : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ sectionAt D u t, ‖p‖ ^ (d+1) ≤ A * t)
    (hD : D ∈ 𝓝 (0:E)) (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) :
    ∀ᶠ x in 𝓝 (0:E), ∀ y ∈ slopes D u x,
      ‖y‖ ≤ A ^ (1 / (d : ℝ)) * ‖x‖ ^ (1 / (d : ℝ)) ∧
      u x ≤ A ^ (1 / (d : ℝ)) * ‖x‖ ^ (1 + 1 / (d : ℝ)) := by
  let M := (A*T) ^ (1 / ((d+1 : ℕ) : ℝ))
  have hb : ∀ p ∈ sectionAt D u T, ‖p‖ ≤ M := fun p hp =>
    root_bound (Nat.succ_pos d) (norm_nonneg p) (sections T ⟨hT.le, le_rfl⟩ p hp)
  have hs : ∀ᶠ x in 𝓝 (0:E), ‖x‖ * M < T :=
    (continuousAt_id.norm.mul_const M).eventually (gt_mem_nhds (by simpa using hT))
  filter_upwards [hD, hs] with x hx hsmall
  intro y hy
  exact local_rates hd hA sections (mem_of_mem_nhds hD) hu (hn x hx) hy
    (height_cutoff hn hx hy hT hb hsmall)
end P21481

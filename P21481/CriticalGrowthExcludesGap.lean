import P21481.NormalizedPreliminary
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem critical_growth_excludes_gap {u : E → ℝ} {κ α : ℝ} (ha : κ < α)
    (hg : ∃ M : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x ∈ sphere (0:E) R, u x ≤ M*R^κ) :
    ¬ ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^α < u x := by
  obtain ⟨M,hM⟩ := hg
  rintro ⟨c,hc,h⟩
  obtain ⟨R,hR,h1,⟨x,hx,h2⟩,h3⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hM.and (h.and ((tendsto_rpow_atTop (sub_pos.mpr ha)) (eventually_gt_atTop (M/c)))))).exists
  change M/c < R^(α-κ) at h3
  rw [Real.rpow_sub hR,div_lt_div_iff₀ hc (Real.rpow_pos_of_pos hR κ),mul_comm _ c] at h3
  exact h3.not_ge (h2.le.trans (h1 x hx))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem density_model_formula {d : ℕ} {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (x : E) :
    (D^((d:ℝ)⁻¹) • modelRadial d ω) x =
      (D/ω)^((d:ℝ)⁻¹) * ‖x‖^(1+(d:ℝ)⁻¹) / (1+(d:ℝ)⁻¹) := by
  rw [show D/ω = D*(1/ω) by ring,Real.mul_rpow hD.le (by positivity)]
  simp only [Pi.smul_apply,smul_eq_mul,modelRadial]
  ring

end P21481

import P21481.RankCapMass
import P21481.CapSector
open scoped Pointwise
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)


/-- The cap lower bound in paired coordinates, even with a fixed positive
inner radius. Only the threshold index depends on the aperture. -/
theorem angular_cap (hd : Module.finrank ℝ E = d) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ e : E, ‖e‖ = 1 → (∀ i : Fin d, q.k ≤ i.val → ⟪(q.p n).v i,e⟫ = 0) →
      ENNReal.ofReal (C*h^(q.k-1)) * singularRadialMeasure μ (T '' ball (0:E) 1) ≤
        singularRadialMeasure μ (T '' rankSector e ρ h) := by
  obtain ⟨r,c,hr,hc,H⟩ := rank_cap_mass μ q hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd0 := zero_lt_one.trans_le hd1
  let b := min 1 (r/4) / (d:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : d*b ≤ 1 := by unfold b; rw [mul_div_cancel₀ _ hd0.ne']; exact min_le_left _ _
  have hb2 : d*b ≤ r/4 := by unfold b; rw [mul_div_cancel₀ _ hd0.ne']; exact min_le_right _ _
  refine ⟨r/8,4⁻¹*c*b^(q.k-1),by positivity,by positivity,?_⟩
  intro h hh hh'
  have hw : d*(b*h) ≤ d*b := by rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hh'
  have ha : b*h ≤ 1 := (le_mul_of_one_le_left (by positivity) hd1).trans (hw.trans hb1)
  filter_upwards [H (b*h) (mul_pos hb hh) ha] with n hn
  intro T hp e he hl
  have hs := cap_sector he hr hh (hw.trans hb1)
    (by nlinarith [mul_le_mul_of_nonneg_right hb2 hh.le]) (by linarith) T
  have H' := (hn T hp e he hl).trans (measure_mono hs)
  have hT : IsOpenMap T := T.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  rw [radial_smul μ (by norm_num : (0:ℝ)<4) (hT _ (rankSector_open _ _ _)).measurableSet] at H'
  have h4 := mul_le_mul_of_nonneg_left H'
    (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal (4:ℝ)⁻¹)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num),mul_pow,← mul_assoc,← mul_assoc,
    ← mul_assoc (ENNReal.ofReal (4:ℝ)⁻¹),← ENNReal.ofReal_mul (by norm_num),
    inv_mul_cancel₀ (by norm_num : (4:ℝ) ≠ 0),ENNReal.ofReal_one,one_mul] at h4
  exact h4
end P21481

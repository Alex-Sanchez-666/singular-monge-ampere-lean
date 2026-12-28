import P21481.Contract

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The minimum-segment argument, with the interior slab estimate as an explicit input.
The boundary contribution is derived by convex translation packing. -/
theorem section_volume_of_segment (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} {z e : E} {ρ : ℝ}
    (hu : ContinuousOn u (closedBall (0:E) 1)) (hu0 : u 0 = 0) (hρ : 0 < ρ)
    (hp : z + ρ • e ∈ sectionAt (closedBall (0:E) 1) u 0)
    (hm : z - ρ • e ∈ sectionAt (closedBall (0:E) 1) u 0)
    (hfin : ∀ t ∈ Ioc (0:ℝ) 1, μ (slopeImage (closedBall (0:E) 1) u
      {x | ‖x‖ < 1 ∧ |⟪e,x⟫| ≤ 2*t/ρ}) ≠ ⊤)
    (hslab : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      μ.real (slopeImage (closedBall (0:E) 1) u
        {x | ‖x‖ < 1 ∧ |⟪e,x⟫| ≤ 2*t/ρ}) ≤ C*t*Real.log (Real.exp 1/t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      μ.real (sectionAt (closedBall (0:E) 1) u t) ≤ C*t*Real.log (Real.exp 1/t) := by
  let D := closedBall (0:E) 1
  have hK1 : IsCompact (sectionAt D u 1) :=
    sectionAt_isCompact (by norm_num : (0:ℝ)<1) (by norm_num) (Subset.rfl) hu
  obtain ⟨Cb,hCb,hboundary⟩ := boundary_volume μ (by simp [D] : (0:E) ∈ D)
    hu0 hK1.isBounded
  obtain ⟨Cs,hCs,hslab⟩ := hslab
  let a : ℝ := (1/2:ℝ)^Module.finrank ℝ E
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨(Cb+Cs)/a, div_pos (by linarith) ha, ?_⟩
  intro t ht
  let I : Set E := slopeImage D u {x | ‖x‖ < 1 ∧ |⟪e,x⟫| ≤ 2*t/ρ}
  let B : Set E := boundarySlopes D u t
  have hBsub : B ⊆ sectionAt D u 1 :=
    fun _ h => sectionAt_mono ht.2 h.1
  have hBfin : μ B ≠ ⊤ := (measure_mono hBsub |>.trans_lt hK1.measure_lt_top).ne
  have hIfin : μ I ≠ ⊤ := hfin t ht
  have hUfin : μ (B ∪ I) ≠ ⊤ := by
    apply ne_of_lt
    calc
      μ (B ∪ I) ≤ μ B + μ I := measure_union_le B I
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hBfin,
        lt_top_iff_ne_top.mpr hIfin⟩
  have hcont := contracted_section_subset hu hu0 ht.1.le hρ hp hm
  have hvol := measureReal_mono (μ := μ) hcont hUfin
  rw [measureReal_midpoint_image] at hvol
  have hb : μ.real B ≤ Cb*t := hboundary t ht
  have hi : μ.real I ≤ Cs*t*Real.log (Real.exp 1/t) := hslab t ht
  have hlog : 1 ≤ Real.log (Real.exp 1/t) := by
    rw [Real.log_div (Real.exp_ne_zero _) ht.1.ne', Real.log_exp]
    linarith [Real.log_nonpos ht.1.le ht.2]
  have hbm : Cb*t ≤ Cb*t*Real.log (Real.exp 1/t) := by
    exact le_mul_of_one_le_right (mul_nonneg hCb ht.1.le) hlog
  have hmain : a * μ.real (sectionAt D u t) ≤
      (Cb+Cs)*t*Real.log (Real.exp 1/t) := by
    have hu' := measureReal_union_le (μ := μ) B I
    change a * μ.real (sectionAt D u t) ≤ μ.real (B ∪ I) at hvol
    nlinarith
  have hd := (le_div_iff₀ ha).mpr
    (show μ.real (sectionAt D u t)*a ≤ (Cb+Cs)*t*Real.log (Real.exp 1/t) by
      simpa [mul_comm] using hmain)
  convert hd using 1
  ring
end P21481

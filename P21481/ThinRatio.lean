import P21481.ThinAxial

open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem thin_non_doubling (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : (ℝ × F) ≃L[ℝ] E)
    (hu : ∀ t z, ‖e (t,z)‖ ≤ |t| + ‖z‖)
    (hl : ∀ t z, |t| ≤ ‖e (t,z)‖)
    (hd : 2 ≤ Module.finrank ℝ E) (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      M * (rankLaw μ).real (thinCylinder e (1/8) (3/8) (s/2)) <
        (rankLaw μ).real (thinCylinder e 0 (1/2) s) := by
  let ν : Measure F := Measure.addHaar
  have : IsProbabilityMeasure (rankLaw μ) := rankLaw_probability μ
  let p := 1-(Module.finrank ℝ E:ℝ)
  have hp : p ≤ -1 := by
    have : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    unfold p
    linarith
  obtain ⟨c,hc,hf,h⟩ := thin_bounds μ ν e hu hl hd
  have hcr := ENNReal.toReal_pos hc.ne' hf
  let a := (2:ℝ)^p
  let b := (1/8:ℝ)^p
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/8),
    thin_log_diverges.eventually (eventually_gt_atTop (M*b/a))] with s hs ht
  obtain ⟨lo,hi⟩ := h s hs
  have hv : 0 < (ν (ball (0:F) s)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos ν _ hs.1).ne' measure_ball_ne_top
  have hlog := axial_log_lower hs.1 (by linarith [hs.2]) hp
  have hlow : c * (ENNReal.ofReal a * ENNReal.ofReal (Real.log ((1/2)/s)) *
      ν (ball 0 s)) ≤ rankLaw μ (thinCylinder e 0 (1/2) s) :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog zero_le) zero_le) zero_le) lo
  have low := ENNReal.toReal_mono (measure_ne_top _ _) hlow
  have high := ENNReal.toReal_mono (ENNReal.mul_ne_top hf
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top)) hi
  have ht' : M*b < Real.log ((1/2)/s)*a := (div_lt_iff₀ ha).mp ht
  have hpos : 0 < Real.log ((1/2)/s) := lt_of_le_of_lt (by positivity : 0 ≤ M*b/a) ht
  change (rankLaw μ (thinCylinder e (1/8) (3/8) (s/2))).toReal ≤ (c * (ENNReal.ofReal b * ν (ball 0 s))).toReal at high
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal hpos.le] at low high
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left high hM) (lt_of_lt_of_le ?_ low)
  convert mul_lt_mul_of_pos_right ht' (mul_pos hcr hv) using 1 <;> ring

end P21481

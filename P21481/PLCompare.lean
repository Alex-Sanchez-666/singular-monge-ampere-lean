import P21481.PLVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E} {f g h : E → ℝ}

theorem pl_power_compare (hD : IsOpen D) (hc : Convex ℝ D)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (if' : IntegrableOn (fun x => Real.exp (f x)) D μ)
    (ig : IntegrableOn (fun x => Real.exp (g x)) D μ)
    (ih : IntegrableOn (fun x => Real.exp (h x)) D μ)
    (hm : ∀ x ∈ D, ∀ y ∈ D, f x + g y ≤ 2 * h ((1/2:ℝ) • x + (1/2:ℝ) • y))
    {n : ℕ} (hn : 0 < n) :
    min (∫ x in D, plPower n (f x) ∂μ) (∫ x in D, plPower n (g x) ∂μ) ≤
      ∫ x in D, plPower n (h x) ∂μ := by
  let ν := (volume : Measure (Fin n → ℝ))
  let κ := μ.prod ν
  let c := ν.real (ball 0 1)
  have hpos : 0 < c := ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_ne_top
  have V (u : E → ℝ) (hu : Continuous u) (hi : IntegrableOn (fun x => Real.exp (u x)) D μ) :
      κ (plLift D n u) ≠ ∞ ∧
      κ.real (plLift D n u) = (∫ x in D, plPower n (u x) ∂μ) * c := by
    have he := pl_lift_volume μ hD hu hi hn
    unfold κ ν
    rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (integral_nonneg fun x => (pl_power_bounds hn (u x)).1)]
    exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top,rfl⟩
  have hv := bm_min_coordinates κ (fun _ => bm_volume_min_pi) _ _ _
    (pl_lift_open hD hf n) (pl_lift_open hD hg n) (pl_lift_open hD hh n)
    (V f hf if').1 (V g hg ig).1 (V h hh ih).1 _ _ (by norm_num) (by norm_num)
    (by norm_num) (pl_lift_midpoint hc hm hn)
  rw [(V f hf if').2,(V g hg ig).2,(V h hh ih).2] at hv
  apply le_of_mul_le_mul_right _ hpos
  exact le_trans (le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le)) hv

/-- The midpoint comparison needed for the second variation. -/
theorem pl_exp_min (hD : IsOpen D) (hc : Convex ℝ D)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (if' : IntegrableOn (fun x => Real.exp (f x)) D μ)
    (ig : IntegrableOn (fun x => Real.exp (g x)) D μ)
    (ih : IntegrableOn (fun x => Real.exp (h x)) D μ)
    (hm : ∀ x ∈ D, ∀ y ∈ D, f x + g y ≤ 2 * h ((1/2:ℝ) • x + (1/2:ℝ) • y)) :
    min (∫ x in D, Real.exp (f x) ∂μ) (∫ x in D, Real.exp (g x) ∂μ) ≤
      ∫ x in D, Real.exp (h x) ∂μ := by
  apply le_of_tendsto_of_tendsto ((pl_integral_limit hf if').min (pl_integral_limit hg ig))
    (pl_integral_limit hh ih)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact pl_power_compare μ hD hc hf hg hh if' ig ih hm hn
end P21481

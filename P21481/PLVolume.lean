import P21481.PLPower
import P21481.PLLift
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) {D : Set E} {f : E → ℝ}

theorem pl_lift_volume (hD : IsOpen D) (hf : Continuous f)
    (hi : IntegrableOn (fun x => Real.exp (f x)) D μ) {n : ℕ} (hn : 0 < n) :
    (μ.prod volume) (plLift D n f) = ENNReal.ofReal (∫ x in D, plPower n (f x) ∂μ) *
      volume (ball (0:Fin n → ℝ) 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Measure.prod_apply (pl_lift_open hD hf n).measurableSet,
    ofReal_integral_eq_lintegral_ofReal (pl_power_integrable hf hi hn)
      (Eventually.of_forall fun x => (pl_power_bounds hn (f x)).1),
    ← lintegral_mul_const' _ _ measure_ball_ne_top,← lintegral_indicator hD.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    have he : Prod.mk x ⁻¹' plLift D n f = ball (0:Fin n → ℝ) (max (1 + f x/n) 0) := by
      ext z
      simp only [mem_preimage,plLift,mem_ofPred_eq,hx,true_and,mem_ball_zero_iff,lt_max_iff]
      simp [not_lt.mpr (norm_nonneg z)]
    rw [he,Measure.addHaar_ball volume _ (le_max_right _ _),Module.finrank_pi,Fintype.card_fin]
    rfl
  have he : Prod.mk x ⁻¹' plLift D n f = ∅ := by ext z; simp [plLift,hx]
  rw [he,measure_empty,indicator_of_notMem hx]

end P21481

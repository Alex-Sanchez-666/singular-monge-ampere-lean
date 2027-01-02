import P21481.AnnularLift
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (p : sphere (0:E) 1)

theorem annular_integrable (F : X) : Integrable (annularLift p F) μ :=
  (annular_continuous p F).integrable_of_hasCompactSupport (annular_support p F)

noncomputable def annularLinear : X →ₗ[ℝ] ℝ where
  toFun F := ∫ x, annularLift p F x ∂μ
  map_add' F G := by
    rw [← integral_add (annular_integrable μ p F) (annular_integrable μ p G)]
    simp [annularLift,mul_add]
  map_smul' a F := by
    simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change (ringBump ‖x‖ / ‖x‖)^2 * (a * F (angDir p x)) = a * ((ringBump ‖x‖ / ‖x‖)^2 * F (angDir p x))
    ring

noncomputable def annularFunctional : X →L[ℝ] ℝ :=
  (annularLinear μ p).mkContinuous (∫ x, annularLift p 1 x ∂μ) (by
    intro F
    change ‖∫ x, annularLift p F x ∂μ‖ ≤ _
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_mul_const]
    apply integral_mono (annular_integrable μ p F).norm ((annular_integrable μ p 1).mul_const _)
    intro x
    simp only [annularLift,norm_mul,Real.norm_of_nonneg (sq_nonneg (ringBump ‖x‖ / ‖x‖)),
      ContinuousMap.one_apply,mul_one]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (sq_nonneg _))

theorem annular_positive (F : X) (h : ∀ y, 0 ≤ F y) (h' : ∃ y, 0 < F y) :
    0 < annularFunctional μ p F := by
  obtain ⟨y,hy⟩ := h'
  have hn : ‖(y:E)‖ = 1 := by simp
  have hd : angDir p (y:E) = y := by
    apply Subtype.ext
    rw [ang_dir_coe p (norm_pos_iff.mp (by rw [hn];norm_num)),hn,inv_one,one_smul]
  have ht : 0 < annularLift p F (y:E) := by
    simpa [annularLift,hd,hn,ring_bump_one] using hy
  exact (annular_continuous p F).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (annular_support p F) (fun x => mul_nonneg (sq_nonneg _) (h _)) ht.ne'
end P21481

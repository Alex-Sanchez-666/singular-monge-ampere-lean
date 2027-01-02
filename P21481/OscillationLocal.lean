import P21481.MedianMassError
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem oscillation_local {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hp : AEMeasurable p μ) {m : E} {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hb : ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 (‖m‖+1) → c ≤ p y ∧ p y ≤ C)
    {r : ℝ} (hr : r < 1) :
    (∀ a : ℝ, IntegrableOn (fun y => |p y-a|) (X ∩ ball m r) μ) ∧
    medianMeanError μ X p m 0 r ≤ C ∧
    ∀ a b : ℝ, medianMeanError μ X p m b r ≤
      medianMeanError μ X p m a r + |max c (min C a)-b| := by
  let S := X ∩ ball m r
  have hf : μ S < ⊤ := (measure_mono (show S ⊆ ball m r from inter_subset_right)).trans_lt measure_ball_lt_top
  have ha : ∀ᵐ y ∂μ.restrict S, c ≤ p y ∧ p y ≤ C := by
    filter_upwards [ae_restrict_mem (ho.measurableSet.inter measurableSet_ball),
      ae_restrict_of_ae hb] with y hy hh
    apply hh
    refine ⟨hy.1,mem_ball_zero_iff.mpr ?_⟩
    have ht := mem_ball.mp hy.2
    rw [dist_eq_norm] at ht
    linarith [norm_sub_norm_le y m]
  have hi (a : ℝ) : IntegrableOn (fun y => |p y-a|) S μ := by
    apply IntegrableOn.of_bound hf (show AEMeasurable (fun y => |p y-a|) μ from (hp.sub aemeasurable_const).norm).aestronglyMeasurable.restrict (C+|a|)
    filter_upwards [ha] with y hy
    change ‖|p y-a|‖ ≤ C+|a|
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_pos (hc.trans_le hy.1)]; exact hy.2) le_rfl)
  refine ⟨hi,?_,?_⟩
  · have h := integral_mono_ae (hi 0) (show IntegrableOn (fun _ => C) S μ from integrableOn_const hf.ne)
      (ha.mono fun y hy => show |p y-0| ≤ C by rw [sub_zero,abs_of_pos (hc.trans_le hy.1)]; exact hy.2)
    rw [setIntegral_const,smul_eq_mul] at h
    unfold medianMeanError
    by_cases hz : μ.real S = 0
    · change _ / μ.real S ≤ C
      rw [hz,div_zero]
      exact hc.le.trans hC
    exact (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr (h.trans_eq (mul_comm _ _))
  intro a b
  let k := max c (min C a)
  have he : ∀ᵐ y ∂μ.restrict S, |p y-b| ≤ |p y-a| + |k-b| := by
    filter_upwards [ha] with y hy
    have hle : |p y-k| ≤ |p y-a| := by
      unfold k
      rcases le_total C a with h|h
      · rw [min_eq_left h,max_eq_right hC,abs_of_nonpos (sub_nonpos.mpr hy.2),
          abs_of_nonpos (sub_nonpos.mpr (hy.2.trans h))]
        linarith
      rw [min_eq_right h]
      rcases le_total c a with h'|h'
      · rw [max_eq_right h']
      rw [max_eq_left h',abs_of_nonneg (sub_nonneg.mpr hy.1),
        abs_of_nonneg (sub_nonneg.mpr (h'.trans hy.1))]
      linarith
    exact (abs_sub_le _ k _).trans (add_le_add hle le_rfl)
  have hk : IntegrableOn (fun _ => |k-b|) S μ := integrableOn_const hf.ne
  have hh := integral_mono_ae (hi b) ((hi a).add hk) he
  change (∫ y in S, |p y-b| ∂μ) ≤ ∫ y in S, |p y-a| + |k-b| ∂μ at hh
  rw [integral_add (hi a) hk,setIntegral_const,smul_eq_mul] at hh
  unfold medianMeanError
  by_cases hz : μ.real S = 0
  · unfold S at hz
    rw [hz,div_zero,div_zero,zero_add]
    exact abs_nonneg _
  unfold S at hz
  apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr
  rw [add_mul,div_mul_cancel₀ _ hz,mul_comm |max c (min C a)-b|]
  exact hh
end P21481

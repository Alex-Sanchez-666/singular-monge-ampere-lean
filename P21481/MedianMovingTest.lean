import P21481.MedianRelativeTests
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem median_moving_test [μ.OuterRegular] [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {q : ι → E → ℝ} {C : ℝ} (hc : 0 < C)
    {K A : Set E} (hk : IsCompact K) (ha : IsCompact A)
    (hb : ∀ᶠ i in l, AEMeasurable (q i) μ ∧ ∀ᵐ x ∂μ, x ∈ K → ‖q i x‖ ≤ C)
    (hw : ∀ O : Set E, MeasurableSet O → O ⊆ K →
      Tendsto (fun i => ∫ x in O, q i x ∂μ) l (𝓝 0))
    {B : ι → Set E} (hm : ∀ᶠ i in l, MeasurableSet (B i) ∧ B i ⊆ K)
    (hu : ∀ O : Set E, IsOpen O → A ⊆ O → ∀ᶠ i in l, B i ⊆ O)
    (hv : Tendsto (fun i => μ.real (B i)) l (𝓝 (μ.real A))) :
    Tendsto (fun i => ∫ x in B i, q i x ∂μ) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(4*C)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : C*δ = ε/4 := by unfold δ; field_simp
  obtain ⟨U,hs,ho,hl⟩ := A.exists_isOpen_lt_of_lt (μ:=μ) (ENNReal.ofReal (μ.real A + δ))
    ((ENNReal.lt_ofReal_iff_toReal_lt ha.measure_lt_top.ne).mpr (lt_add_of_pos_right _ hd))
  let O := U ∩ K
  have hO : MeasurableSet O := ho.measurableSet.inter hk.measurableSet
  have hfin : μ O < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right) hk.measure_lt_top
  have hsmall : μ.real O < μ.real A + δ :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).mp ((measure_mono inter_subset_left).trans_lt hl)
  filter_upwards [hm,hu U ho hs,hb,(hw O hO inter_subset_right).eventually
    (Metric.ball_mem_nhds _ (half_pos hε)),hv.eventually
    (lt_mem_nhds (sub_lt_self _ hd))] with i hi hi' hq ht hv'
  have sub : B i ⊆ O := subset_inter hi' hi.2
  have hiq : IntegrableOn (q i) O μ := by
    apply IntegrableOn.of_bound hfin hq.1.aestronglyMeasurable.restrict C
    filter_upwards [ae_restrict_mem hO,ae_restrict_of_ae hq.2] with x hx hx'
    exact hx' hx.2
  have h := norm_setIntegral_le_of_norm_le_const_ae' (μ:=μ) (f:=q i) (C:=C)
    (s:=O \ B i) (lt_of_le_of_lt (measure_mono sdiff_subset) hfin)
    (hq.2.mono fun x hx hx' => hx hx'.1.2)
  rw [setIntegral_sdiff hi.1 hiq sub,measureReal_sdiff sub hi.1 hfin.ne] at h
  rw [dist_zero_right] at ht
  change μ.real A - δ < μ.real (B i) at hv'
  rw [dist_zero_right]
  have h' := mul_lt_mul_of_pos_left
    (show μ.real O - μ.real (B i) < 2*δ by linarith) hc
  have htri := norm_sub_le (∫ x in O, q i x ∂μ)
    ((∫ x in O, q i x ∂μ) - ∫ x in B i, q i x ∂μ)
  rw [sub_sub_cancel] at htri
  linarith
end P21481

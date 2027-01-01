import P21481.PlaneShortLength
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_ratio_log (hd : Module.finrank ℝ E = d) (hd2 : d = 2)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) :
    ∀ᶠ t in atTop, Real.log t / 8 ≤ Real.log ((p t).l 0 / 2 / (p t).l k) := by
  have hδ : 0 < (1:ℝ)/8 := by norm_num
  obtain ⟨C,hC,h⟩ := plane_short_length hd hd2 u hu L a hf p k hk hs hδ
  have hh := rank_one_diameter_lower hd u hu L a hf p k hk hs hδ
  obtain ⟨c,hc,_,_,_,_,he,_⟩ := hs
  filter_upwards [h,hh,he,eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (8*(Real.log C+Real.log 2-Real.log c)))] with t ht h1 h2 hp h3
  have h4 := (mul_le_mul_of_nonneg_left h1 hc.le).trans
    (h2.1 0 (show (0:Fin d) < k from by change 0 < k.val; omega))
  have hl := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hp _)) h4
  have hu' := Real.log_le_log ((p t).pos k) ht
  rw [Real.log_mul hc.ne' (by positivity),Real.log_rpow hp] at hl
  rw [Real.log_mul hC.ne' (by positivity),Real.log_rpow hp] at hu'
  rw [Real.log_div (half_pos ((p t).pos 0)).ne' ((p t).pos k).ne',
    Real.log_div ((p t).pos 0).ne' (by norm_num)]
  linarith
end P21481

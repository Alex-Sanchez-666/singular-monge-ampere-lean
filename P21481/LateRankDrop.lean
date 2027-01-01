import P21481.LateSpanAtOne
import P21481.DiamVolumeLower
import P21481.NormalizedVolumeSmall
import P21481.SectionSpanRank
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem late_rank_drop (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : ℕ → Set (E → ℝ)} {s ε : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (he : ∀ i, 0 < ε i) (he0 : Tendsto ε atTop (𝓝 0))
    (hp : ∀ i, ∀ f ∈ U i, ∃ u : EntirePotential μ, u.f = f ∧ u.Pinched (1/2))
    (hv : ∀ i, ∀ f ∈ U i, ∀ t ≥ s i,
      μ.real (sectionAt univ f t) ≤ ε i * t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹))
    {C : C(Ioi (0:ℝ), NonemptyCompacts E)} (hc : C ∈ lateFamily U s) :
    longDimension C < Module.finrank ℝ E := by
  obtain ⟨hcv,hspan⟩ := late_span_at_one hc
  rw [longDimension,hspan]
  apply section_span_rank_lt μ hcv (lateFamily_zero hc _)
  obtain ⟨i,f,t,A,hi,ht,hf,ha,hA⟩ := lateFamily_sequence hc
  choose g hn hb hg using fun n => (ha n).sections
  have hlim : Tendsto (fun n => A n baseHeight) atTop (𝓝 (C baseHeight)) :=
    ((continuous_eval_const baseHeight).tendsto C).comp hA
  have hvlim : Tendsto (fun n => μ.real (A n baseHeight : Set E)) atTop
      (𝓝 (μ.real (C baseHeight : Set E))) := by
    have h := moving_body_mass μ hlim
      (fun n => by rw [hg]; exact sectionAt_convex _ _ _) (isCompact_closedBall (0:E) 1)
      (fun n => by rw [hg]; exact hb n)
    exact (ENNReal.tendsto_toReal ((C baseHeight).isCompact.measure_lt_top (μ:=μ)).ne).comp h
  have hu : ∀ᶠ n in atTop, μ.real (A n baseHeight : Set E) ≤
      (2*ε (i n))^Module.finrank ℝ E * ε (i n) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n h
    have hnt := (ha n).1
    have hd := (ha n).2.2.1 _ hnt
    have hlow : t n / diam (sectionAt univ (f n) (t n)) ≤
        2 * μ.real (sectionAt univ (f n) (t n)) := by
      obtain ⟨u,heq,hu⟩ := hp _ _ (hf n)
      rw [← heq]
      exact u.diam_volume_lower hu hnt
    have hst : s (i n) ≤ t n := (one_le_div (hs _)).mp h
    have hhi := normalized_volume_small (Module.finrank ℝ E) hd hnt
      measureReal_nonneg (he (i n)) hlow (hv _ _ (hf n) _ hst)
    rw [(ha n).2.2.2,show baseHeight.val = 1 from rfl,mul_one,measureReal_def,
      μ.addHaar_smul_of_nonneg (inv_pos.mpr hd).le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    exact hhi
  have hε := he0.comp hi
  have hzero : Tendsto (fun n => (2*ε (i n))^Module.finrank ℝ E * ε (i n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (((hε.const_mul 2).pow (Module.finrank ℝ E)).mul hε)
  have hle := le_of_tendsto_of_tendsto hvlim hzero hu
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle measureReal_nonneg) |>.resolve_right
    ((C baseHeight).isCompact.measure_lt_top (μ:=μ)).ne

end P21481

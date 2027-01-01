import P21481.PlaneVolumeArithmetic
import P21481.PlaneMomentLogFloor
import P21481.PlaneRatioLog
import P21481.NormalizedSectionThin
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_frame_volume (hd : Module.finrank ℝ E = d) (hd2 : d = 2)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) :
    ∃ m > (0:ℝ), ∃ H > (0:ℝ), ∀ᶠ t in atTop,
      m*t*Real.log t ≤ volumeFactor (L t)*diam (sectionAt univ u.f t) ∧
      volumeFactor (L t)*diam (sectionAt univ u.f t) ≤ H*t*Real.log t := by
  let M := 2*(Module.finrank ℝ E:ℝ)
  have hM : 0 < M := by unfold M; rw [hd,hd2]; norm_num
  let r := μ.real (ball (0:E) (1/2)) / (9/2)
  have hr : 0 < r := by
    exact div_pos (ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num : (0:ℝ) < 1/2)).ne' measure_ball_ne_top) (by norm_num)
  have hK : 0 < 2*(M+1)*μ.real (closedBall (0:E) M) :=
    mul_pos (by positivity) (ENNReal.toReal_pos (measure_closedBall_pos μ _ hM).ne' measure_closedBall_lt_top.ne)
  obtain ⟨b,hb,hlo⟩ := plane_moment_log_floor (d:=d) μ (hd.trans hd2)
  have hratio := plane_ratio_log hd hd2 u hu L a hf p k hk hs
  obtain ⟨c,hc,_,_,_,_,he,_⟩ := hs
  obtain ⟨B,hB,hframe⟩ := frame_linear_eccentricity u.convex u.nonneg L a hf p one_pos
    (u.section_diameter_positive le_rfl hu 1 one_pos)
  obtain ⟨A,hA,hbound⟩ := slab_moment_upper μ (p 1).w hB
  refine ⟨_,div_pos hb (mul_pos (by norm_num : (0:ℝ)<8) hK),2*A/(r*c),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,he,hratio,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with t ht1 h hl hlog
  have ht := zero_lt_one.trans_le ht1
  have hp := (p t).pos 0
  have hk' := sectionAt_isCompact (u:=u.f) one_pos ht.le (subset_univ _)
    ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  have hx := axis_le_diameter (p t) hk'.isBounded (hf t ht).1
  obtain ⟨T,D,hpair,hDT,hD⟩ := paired_coordinates (L t) ht hp
  have hma (S : Set E) (hS : MeasurableSet S) :
      ENNReal.ofReal (1-1/2) * singularRadialMeasure μ S ≤ μ (slopeImage univ u.f S) ∧
      μ (slopeImage univ u.f S) ≤ ENNReal.ofReal (1+1/2) * singularRadialMeasure μ S := by
    rw [← u.mass S hS]
    exact hu S hS
  obtain ⟨_,_,h5,h6,_⟩ := view_mass_volume μ T (L t) D ht (div_pos ht hp) hM (le_refl (1/2))
    hpair hDT u.convex u.nonneg u.zero (hf t ht).1 (hf t ht).2 hma
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_pos ht hp).le] at h5 h6
  exact plane_volume_arithmetic hA hc hr hK ht hp (volumeFactor_pos _)
    (h.1 0 (by change 0 < k.val; omega)) hx
    ((mul_le_mul_of_nonneg_left hl hb.le).trans (hlo (p t) k D hD))
    (hbound t ht1 (p t) hp le_rfl (fun i => hx.trans (by simpa using hframe t ht1 i)) D hD)
    h5 h6 hlog
end P21481

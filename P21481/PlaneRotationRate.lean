import P21481.PlaneShortLength
import P21481.PlaneDyadicTail
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_rotation_rate (hd : Module.finrank ℝ E = d) (hd2 : d = 2)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/4)
    (V : Submodule ℝ E)
    (hv : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection)) :
    ∃ D > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      dist (longPlane (p t).w k.val).starProjection V.starProjection ≤ D*t^(2*δ-1/2) := by
  obtain ⟨C,hC,hl⟩ := plane_short_length hd hd2 u hu L a hf p k hk hs hδ
  have hb := rank_one_diameter_lower hd u hu L a hf p k hk hs hδ
  obtain ⟨c,hc,_,_,_,_,he,_⟩ := hs
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hB : 0 < B := by unfold B; rw [hd,hd2]; norm_num
  apply plane_dyadic_tail (C:=(2*2*B^2/1)*(C/c)) (by positivity) (by linarith) hv
  filter_upwards [eventually_gt_atTop 0,hl,hb,he] with t ht ht' hb' he'
  have h0 : c*t^(1/2-δ) ≤ (p t).l 0 :=
    (mul_le_mul_of_nonneg_left hb' hc.le).trans (he'.1 0 (by change (0 : Fin d).val < k.val; simp [hk]))
  have hm : ∀ i < k, 1*(p t).l 0 ≤ (p t).l i := by
    intro i hi
    have h : i = 0 := by
      change i.val < k.val at hi
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    rw [h,one_mul]
  have hr := section_plane_rotation (p t) (p (2*t)) k u.nonneg
    (show (1:ℝ) ≤ 2 by norm_num) hB one_pos
    (show 2*t ∈ Icc t (2*t) from ⟨by linarith,le_rfl⟩)
    (hf t ht).1 (hf t ht).2 (hf _ (by positivity)).1 (hf _ (by positivity)).2 hm
  refine hr.trans ?_
  rw [mul_assoc (2*2*B^2/1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ C*t^δ/(c*t^(1/2-δ)) := (div_le_div_of_nonneg_right ht' ((p t).pos 0).le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h0)
    _ = C/c*t^(2*δ-1/2) := by
      rw [show 2*δ-1/2 = δ-(1/2-δ) by ring,Real.rpow_sub ht δ (1/2-δ)]
      ring
end P21481

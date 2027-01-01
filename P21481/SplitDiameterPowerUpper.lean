import P21481.LongMomentUpper
import P21481.SplitVolumeLower
import P21481.UniformHeightBound
import P21481.LateFamilyNonempty
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem split_diameter_power_upper
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 2 ≤ k.val)
    (hs : AxisSplitting u.f L p k) :
    ∃ C > (0:ℝ), ∀ᶠ t in atTop, diam (sectionAt univ u.f t)^(k.val+1) ≤ C*t := by
  let M := 2*(Module.finrank ℝ E:ℝ)
  have hM : 0 < M := by
    have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold M
    positivity
  let r := μ.real (ball (0:E) (1/2)) / (9/2)
  have hr : 0 < r := by
    unfold r
    exact div_pos (ENNReal.toReal_pos (measure_ball_pos μ (0:E) (by norm_num : (0:ℝ) < 1/2)).ne' measure_ball_ne_top) (by norm_num)
  obtain ⟨c,hc,_,_,_,_,he,_⟩ := hs
  obtain ⟨b,hb,hvol⟩ := split_volume_lower u.f L a hf p k hc (he.mono fun _ h => h.1)
  obtain ⟨A,hA,hbound⟩ := long_moment_upper μ (p 1).w k hk
  refine ⟨A/(r*b*c),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,he,hvol] with t ht hl hv
  let X := diam (sectionAt univ u.f t)
  have hx : 0 < X := u.section_diameter_positive le_rfl hu t ht
  have hm := mul_pos hc hx
  obtain ⟨T,D,hpair,hDT,hD⟩ := paired_coordinates (L t) ht hm
  have hma (S : Set E) (hS : MeasurableSet S) :
      ENNReal.ofReal (1-1/2) * singularRadialMeasure μ S ≤ μ (slopeImage univ u.f S) ∧
      μ (slopeImage univ u.f S) ≤ ENNReal.ofReal (1+1/2) * singularRadialMeasure μ S := by
    rw [← u.mass S hS]
    exact hu S hS
  have h := (view_mass_volume μ T (L t) D ht (div_pos ht hm) hM (le_refl (1/2))
    hpair hDT u.convex u.nonneg u.zero (hf t ht).1 (hf t ht).2 hma).2.2.1
  rw [le_div_iff₀ (volumeFactor_pos _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_pos ht hm).le] at h
  have H : r * (b * X^k.val) ≤ t/(c*X)*A :=
    (mul_le_mul_of_nonneg_left hv hr.le).trans
      (h.trans (mul_le_mul_of_nonneg_left (hbound (p t) hm hl.1 D hD) (div_pos ht hm).le))
  rw [show t/(c*X)*A = t*A/(c*X) by ring,le_div_iff₀ hm] at H
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < r*b*c),pow_succ]
  change X^k.val * X * (r*b*c) ≤ A*t
  linarith only [H]

end P21481

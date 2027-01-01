import P21481.PackingDirection
import P21481.DepthTiltSlopes
import P21481.PairedSetVolume
import P21481.RadialOpen
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem symmetric_depth_packing (μ : Measure E) [μ.IsAddHaarMeasure]
    {D S : Set E} {w : E → ℝ} {H : ℝ} {e : E}
    (hc : ConvexOn ℝ D w) (hu : ContinuousOn w (closure S))
    (ho : IsOpen S) (hv : Convex ℝ S) (hb : Bornology.IsBounded S) (hs : S ⊆ D)
    (hz : (0:E) ∈ S) (he : e ∈ S) (ha : -e ∈ S) (hh : 0 < H) (hw : w e = -H)
    (hf : ∀ z ∈ frontier S, 0 ≤ w z) (hl : ∀ z ∈ S, -2*H ≤ w z ∧ w z ≤ 0)
    (hm : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D w A) = singularRadialMeasure μ A)
    {N : ℕ} (hn : 0 < N) (hout : (1+1/(2*(N:ℝ))) • e ∉ S) :
    (N:ℝ) * (1/32:ℝ)^Module.finrank ℝ E ≤ 2 := by
  obtain ⟨v,hv',hstep⟩ := packing_direction ho hv hz hn hh hout
  have hsub := depth_tilt_slopes hc hu hb.isCompact_closure hs he hh hw hf
  have ht : μ (slopeImage D w S) ≠ ⊤ := by
    rw [hm S hs ho.measurableSet]
    obtain ⟨r,hr,hi⟩ := hb.subset_closedBall_lt 0 (0:E)
    exact ne_of_lt ((measure_mono hi).trans_lt (by
      rw [singularRadialMeasure_closedBall μ hr]; exact ENNReal.ofReal_lt_top))
  have hpos : 0 < μ (slopeImage D w S) := by
    rw [hm S hs ho.measurableSet]
    obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho 0 hz
    apply lt_of_lt_of_le _ (measure_mono hi)
    rw [singularRadialMeasure_ball μ hr]
    exact ENNReal.ofReal_pos.mpr hr
  have hpatch : polarPatch S e (-e) H ⊆ slopeImage D w S :=
    fun p hp => hsub (show ∀ z ∈ S, ⟪p,z-e⟫ ≤ H/2 from fun z hz => by linarith [hp.2 z hz])
  have hfin := (measure_mono hpatch |>.trans_lt (lt_top_iff_ne_top.mpr ht)).ne
  have hlow := measureReal_mono (μ:=μ) (innerCopy_slopes hv hs he ha hl) hfin
  have hi : innerCopy e (-e) S = (1/2:ℝ) • S := by ext x; simp [innerCopy]
  rw [hi,measureReal_def,μ.addHaar_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hlow
  have hhi := patch_packing μ N hh hv' hstep ht hsub
  have h := (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg N)).trans hhi
  have h2 : μ (slopeImage D w S) = 2 * μ (slopeImage D w ((1/2:ℝ) • S)) :=
    (hm _ hs ho.measurableSet).trans (radial_half_section μ hs hv hz ho hm)
  have hp := ENNReal.toReal_pos hpos.ne' ht
  rw [measureReal_def,h2,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at h
  rw [h2,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hp
  rw [← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by linarith)

end P21481

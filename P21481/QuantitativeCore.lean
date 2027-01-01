import P21481.GainBallThreshold
import P21481.TwoAxisFailure
import P21481.FixedSliceRadius
import P21481.FrameTailNoBall
import P21481.CoreTubeTail
import P21481.FixedLongComponent
import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem quantitative_core (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2)) {B : ℝ} (hB : 0 < B) :
    ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioo (0:ℝ) δ₀, ∀ {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
      (k : Fin d), 2 ≤ k.val → ∀ R > (0:ℝ), (∀ i < k, R ≤ p.l i) →
      64*B*p.l k ≤ δ^(d+3)*R →
      ∀ V : Submodule ℝ E, dist (longPlane p.w k.val).starProjection V.starProjection ≤ 1/2 →
      ∀ {t : ℝ}, 0 < t → L ⁻¹' sectionAt univ u.f t ⊆ closedBall 0 B →
      ∀ z : Vᗮ, closedBall (L.symm z) δ ⊆ L ⁻¹' sectionAt univ u.f (2*t) →
        (z:E) ∈ sectionAt univ u.f t := by
  obtain ⟨M,hM,H⟩ := entire_rank_upper μ u hu hB
  obtain ⟨δ₀,hδ₀,hgain⟩ := gain_ball_threshold μ hd hM
  refine ⟨min δ₀ 1,lt_min hδ₀ one_pos,?_⟩
  intro δ h L p k hk R hR hl hg V hv t ht ho z hb
  have hδ := h.1
  have hδ' := (h.2.trans_le (min_le_right _ _)).le
  by_contra hz
  obtain ⟨T,_,hpair,_,_⟩ := paired_coordinates L ht one_pos
  let f := fun x => u.f (T x) / t
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ b a h₁ h₂ he
    unfold f
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_div_assoc,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (u.convex.2 (mem_univ _) (mem_univ _) h₁ h₂ he) ht.le
  have hs (v : ℝ) : sectionAt univ f v = L ⁻¹' sectionAt univ u.f (t*v) := by
    simpa only [preimage_univ] using sectionAt_coord_change T L ht hpair univ u.f v
  have hn (x) : 0 ≤ f x := div_nonneg (u.nonneg _) ht.le
  have h₁ : L.symm z ∉ sectionAt univ f 1 := by
    rwa [hs,mul_one,mem_preimage,L.apply_symm_apply]
  have h₂ : closedBall (L.symm z) δ ⊆ sectionAt univ f 2 := by rwa [hs,mul_comm t]
  have hout : sectionAt univ f 1 ⊆ closedBall 0 B := by rwa [hs,mul_one]
  have hbound := section_height_bound (fun x _ => hn x) hout (by norm_num : (0:ℝ) < 2)
  rw [max_eq_right (by norm_num : (1:ℝ) ≤ 2)] at hbound
  have hm := mem_closedBall_zero_iff.mp (hbound (h₂ (mem_closedBall_self hδ.le)))
  have hmem : L (L.symm z) ∈ Vᗮ := by rw [L.apply_symm_apply]; exact z.property
  have hsmall : 2*(8/δ)*‖L (L.symm z)‖ ≤ δ^(d+2)*R := by
    rw [show 2*(8/δ)*‖L (L.symm z)‖ = 16*‖L (L.symm z)‖/δ by ring,div_le_iff₀ hδ]
    have hb' := (fixed_slice_radius p k V hv hmem).trans
      (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) (p.pos k).le))
    rw [pow_succ δ (d+2)] at hg
    linarith
  obtain ⟨G,hG,hball,hmass⟩ := two_axis_failure μ hd (by omega) p ht hR hδ hδ' hpair
    (fun i hi => hl i (show i.val < k.val by omega)) hf hn (by simp [f,u.zero]) h₂ h₁ hsmall
  have hw : 0 < (2:ℝ)^(1-(d:ℝ))/δ^(d+2)/(8/δ) := by positivity
  have h1 := H ht L T hpair ho G hG _ hw hmass
  have hh := (mul_le_mul_of_nonneg_left (measure_mono hball) bot_le).trans h1
  rw [μ.addHaar_ball_center (L.symm z) (δ/16)] at hh
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw.le,ENNReal.toReal_ofReal hM.le] at h2
  exact (hgain δ ⟨hδ,h.2.trans_le (min_le_left _ _)⟩).not_ge h2

end P21481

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

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem short_core_threshold (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2)) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    let r := 8/δ
    ∃ η > (0:ℝ), ∀ {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
      (k : Fin d), 0 < k.val → p.l k / p.l 0 ≤ η →
      (∀ i < k, 2*p.l k*(2*B) ≤ p.l i*(1/(4*r*d))) →
      ∀ V : Submodule ℝ E, dist (longPlane p.w k.val).starProjection V.starProjection ≤ 1/2 →
      ∀ {t : ℝ}, 0 < t → L ⁻¹' sectionAt univ u.f t ⊆ closedBall 0 B →
      ∀ z : Vᗮ, closedBall (L.symm z) δ ⊆ L ⁻¹' sectionAt univ u.f (2*t) →
        (z:E) ∈ sectionAt univ u.f t := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨η,hη,hno⟩ := frame_tail_no_ball μ hd u hu hB hr
    (by positivity : 0 < 1/(4*r*d*(2*B))) (by positivity : 0 < δ/16)
  refine ⟨η,hη,?_⟩
  intro L p k hk hg hl V hv t ht ho z hb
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
  have hlong := fixed_long_component p k V hv hmem hm hl
  apply hno p k hk hg ht T hpair ho (L.symm z)
  intro y hy
  obtain ⟨x,⟨hx,hx'⟩,hxy⟩ := core_failure_ball hf hn (by simp [f,u.zero]) hδ h₂ h₁ hy
  have hx'' : ‖x‖ < r := hx.trans_lt (div_lt_div_of_pos_right (by norm_num) hδ)
  exact ⟨x,core_tube_tail p.v k.val (by positivity) hr hd' hm hx'' hx' hlong,hxy⟩

end P21481

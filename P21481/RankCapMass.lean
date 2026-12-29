import P21481.CapSum
import P21481.CapCover
import P21481.LongSection
import P21481.ScaleMeasure
open scoped Pointwise
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

/-- Uniform mass at scale a around each long unit direction. The target is
a tube of radius d a around the radial interval (r,2]. -/
theorem rank_cap_mass (hd : Module.finrank ℝ E = d) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ e : E, ‖e‖ = 1 → (∀ i : Fin d, q.k ≤ i.val → ⟪(q.p n).v i,e⟫ = 0) →
      ENNReal.ofReal (c*a^(q.k-1)) * singularRadialMeasure μ (T '' ball (0:E) 1) ≤
        singularRadialMeasure μ (T '' rankCap e r (d*a)) := by
  obtain ⟨b,hb,he⟩ := long_uniform_ratio q
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let r := 1/(4*(d:ℝ))
  have hr : 0 < r := by unfold r; positivity
  let M := 1+2/b
  have hM : 0 < M := by unfold M; positivity
  let N := Fintype.card (Fin d × Bool × Bool)
  have hN : 0 < (N:ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos)
  let c := (N:ℝ)⁻¹ * (M^(1-(d:ℝ))/12)
  refine ⟨r,c,hr,by unfold c; positivity,?_⟩
  intro a ha ha'
  filter_upwards [he,tail_small μ q hd (half_pos ha) (by norm_num : (0:ℝ)<1/6)] with n hi ht
  intro T hp e hu hl
  have hT : IsOpenMap T := T.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  have hf : singularRadialMeasure μ (T '' ball (0:E) 1) ≠ ∞ := by
    have hk := (isCompact_closedBall (0:E) 1).image T.continuous_of_finiteDimensional
    obtain ⟨R,hR,h⟩ := hk.isBounded.subset_closedBall_lt 0 (0:E)
    apply ne_of_lt
    apply (measure_mono ((image_mono ball_subset_closedBall).trans h)).trans_lt
    rw [singularRadialMeasure_closedBall μ hR]
    exact ENNReal.ofReal_lt_top
  have hcover := cap_cover (q.p n).v q.k e
    (show (d:ℝ)*(2*r) ≤ 1/2 by unfold r; apply le_of_eq; field_simp; norm_num) ha T
  let w := a^(q.k-1)/2*M^(1-(d:ℝ))
  have hw : 0 < w := by unfold w; positivity
  have H := cap_sum (singularRadialMeasure μ)
    (fun j => T '' capPatch (q.p n).v q.k e r a j)
    (C:=T '' rankCap e r (d*a)) hf hcover
    (radial_smul μ (by norm_num : (0:ℝ)<2/3)
      (hT _ isOpen_ball).measurableSet).le (ht T hp) hw (by
      intro j
      obtain ⟨S,hs,hx,hG⟩ := cap_patch_map (q.p n) (q.heights n).1 hp q.rankPos
        q.rankLt hb hi hu hl r ha ha' j
      apply cap_transport μ hd T S (capPatch_open _ _ _ _ _ _) _
        (show 0 < a^(q.k-1)/2 by positivity) hM hs (fun x _ => hx x) hG
      rintro ⟨_,h,_⟩
      rw [map_zero,mul_zero] at h
      exact (not_lt_of_ge hr.le) h)
  have H' := mul_le_mul_of_nonneg_left H
    (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal (N:ℝ)⁻¹)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show (N:ℝ)⁻¹ * (w*(1/6)) = c*a^(q.k-1) by unfold w c; ring,
    ← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hN.ne',ENNReal.ofReal_one,one_mul] at H'
  exact H'
end P21481

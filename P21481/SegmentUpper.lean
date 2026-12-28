import P21481.Dyadic
import P21481.Segment

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- A nonzero zero-rank slope forces the logarithmic section-volume upper bound.
The singular radial comparison is imposed on full slope images of Borel sets. -/
theorem segment_upper (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ}
    (hu : ContinuousOn u (closedBall (0:E) 1)) (hu0 : u 0 = 0)
    (hn : ∀ z ∈ closedBall (0:E) 1, 0 ≤ u z) {M : ℝ} (hM : 0 < M)
    (hma : ∀ s ⊆ ball (0:E) 1, MeasurableSet s →
      μ (slopeImage (closedBall (0:E) 1) u s) ≤
        ENNReal.ofReal M * singularRadialMeasure μ s)
    (hseg : ∃ p ∈ slopes (closedBall (0:E) 1) u 0, p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      μ.real (sectionAt (closedBall (0:E) 1) u t) ≤
        C*t*Real.log (Real.exp 1/t) := by
  obtain ⟨p,hp,hp0⟩ := hseg
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  let e : E := ‖p‖⁻¹ • p
  let ρ : ℝ := ‖p‖/2
  let z : E := (1/2:ℝ) • p
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, hpn.ne']
  have hρ : 0 < ρ := half_pos hpn
  have hrhoe : ρ • e = z := by
    dsimp [ρ,e,z]
    rw [smul_smul]
    congr 1
    field_simp
  have hpK : p ∈ sectionAt (closedBall (0:E) 1) u 0 := by
    rw [sectionAt_zero hu0]
    exact hp
  have h0K : (0:E) ∈ sectionAt (closedBall (0:E) 1) u 0 := by
    intro x hx
    simpa using neg_nonpos.mpr (hn x hx)
  have hplus : z + ρ • e ∈ sectionAt (closedBall (0:E) 1) u 0 := by
    rw [hrhoe]
    have hz : z+z=p := by dsimp [z]; rw [← add_smul]; norm_num
    rwa [hz]
  have hminus : z - ρ • e ∈ sectionAt (closedBall (0:E) 1) u 0 := by
    simpa [hrhoe] using h0K
  let S (t : ℝ) : Set E := {x | ‖x‖ < 1 ∧ |⟪e,x⟫| ≤ 2*t/ρ}
  have hSsub (t : ℝ) : S t ⊆ ball (0:E) 1 :=
    fun x hx => by simpa using hx.1
  have hSmeas (t : ℝ) : MeasurableSet (S t) :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (show Continuous (fun x : E => ⟪e,x⟫) from
        continuous_const.inner continuous_id).abs continuous_const).measurableSet
  have hnuFin (t : ℝ) : singularRadialMeasure μ (S t) ≠ ⊤ := by
    apply ne_of_lt
    calc
      singularRadialMeasure μ (S t) ≤ singularRadialMeasure μ (ball (0:E) 1) :=
        measure_mono (hSsub t)
      _ < ⊤ := by rw [singularRadialMeasure_ball μ (by norm_num)]; finiteness
  have hfin (t : ℝ) : μ (slopeImage (closedBall (0:E) 1) u (S t)) ≠ ⊤ :=
    (hma (S t) (hSsub t) (hSmeas t) |>.trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hnuFin t)))).ne
  obtain ⟨Cr,hCr,hr⟩ := slab_radial μ he (div_pos (by norm_num : (0:ℝ)<2) hρ)
  have hslab : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      μ.real (slopeImage (closedBall (0:E) 1) u (S t)) ≤
        C*t*Real.log (Real.exp 1/t) := by
    refine ⟨M*Cr,mul_pos hM hCr,?_⟩
    intro t ht
    have hb := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hnuFin t))
      (hma (S t) (hSsub t) (hSmeas t))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le] at hb
    have heq : (2/ρ)*t = 2*t/ρ := by ring
    have hrad : (singularRadialMeasure μ).real (S t) ≤
        Cr*t*Real.log (Real.exp 1/t) := by
      simpa [S,heq] using hr t ht
    have hh := mul_le_mul_of_nonneg_left hrad hM.le
    change μ.real (slopeImage (closedBall (0:E) 1) u (S t)) ≤
      M*(singularRadialMeasure μ).real (S t) at hb
    nlinarith
  exact section_volume_of_segment μ hu hu0 hρ hplus hminus (fun t _ => hfin t) hslab
end P21481

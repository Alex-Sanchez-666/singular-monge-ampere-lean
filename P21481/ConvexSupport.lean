import P21481.TargetSupport
import P21481.Density
import Mathlib.Analysis.Convex.Measure

open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E}

theorem slopes_in_closure (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hd : ball (0:E) 1 ⊆ closure {x | ∃ y ∈ X, y ∈ slopes (ball 0 1) u x})
    (hX : Convex ℝ X) {x : E} (hx : x ∈ ball (0:E) 1) :
    slopes (ball 0 1) u x ⊆ closure X := by
  intro p hp
  by_contra h
  obtain ⟨f,b,hb,hp'⟩ := geometric_hahn_banach_closed_point hX.closure isClosed_closure h
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have he (q : E) : ⟪q,v⟫ = f q := by
    rw [real_inner_comm v q, InnerProductSpace.toDual_symm_apply]
  have hl := slopes_in_closed_halfspace hc hd (v:=v) (b:=b)
    (fun q hq => (he q).trans_le (hb q hq).le) hx hp
  exact hp'.not_ge ((he p).symm.trans_le hl)

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Q : E → E}

theorem haar_ac_radial (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ ≪ singularRadialMeasure μ := by
  apply withDensity_absolutelyContinuous'
  · exact (by fun_prop : Measurable _).aemeasurable
  filter_upwards [show ∀ᵐ x ∂μ, x ≠ 0 by simp [ae_iff]] with x hx
  have hn := norm_pos_iff.mpr hx
  have hd : 0 < (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) :=
    mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
      (ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 zero_lt_one)) measure_ball_ne_top)
  exact (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hd) (Real.rpow_pos_of_pos hn _))).ne'

theorem dense_slopes_of_law (hQ : Measurable Q)
    (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x)
    (hX : ∀ᵐ y ∂(rankLaw μ).map Q, y ∈ X) :
    ball (0:E) 1 ⊆ closure {x | ∃ y ∈ X, y ∈ slopes (ball 0 1) u x} := by
  have h : ∀ᵐ x ∂μ, x ∈ ball (0:E) 1 → ∃ y ∈ X, y ∈ slopes (ball 0 1) u x := by
    apply (haar_ac_radial μ).ae_le
    apply ae_imp_of_ae_restrict
    filter_upwards [hsel, ae_of_ae_map hQ.aemeasurable hX] with x hx hx'
    exact ⟨Q x,hx',hx⟩
  intro x hx
  exact closure_mono (fun z hz => hz.2 hz.1)
    (isOpen_ball.inter_closure ⟨hx, (Measure.dense_of_ae h) x⟩)

end P21481

import P21481.TailSmall
import P21481.ScaleMeasure
open scoped Pointwise
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

/-- Concentration in direction, expressed via the paired unit rank ball.
The discarded central ball costs exactly its relative radius. -/
theorem angular_concentration (hd : Module.finrank ℝ E = d) {h ε : ℝ}
    (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      singularRadialMeasure μ (T '' {x | ‖x‖ < 1 ∧ ∃ i : Fin d, q.k ≤ i.val ∧
        h*‖x‖ < |⟪(q.p n).v i,x⟫|}) ≤
      ENNReal.ofReal ε * singularRadialMeasure μ (T '' ball (0:E) 1) := by
  let r := ε/2
  have hr : 0 < r := half_pos he
  filter_upwards [tail_small μ q hd (mul_pos hh hr) hr] with n H
  intro T hp
  let B := T '' ball (0:E) 1
  have ho : IsOpenMap T := T.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  have hm : MeasurableSet B := (ho _ isOpen_ball).measurableSet
  let G := shortTail (q.p n).v q.k (h*r)
  have hsub : T '' {x | ‖x‖ < 1 ∧ ∃ i : Fin d, q.k ≤ i.val ∧
        h*‖x‖ < |⟪(q.p n).v i,x⟫|} ⊆ (r • B) ∪ (T '' G) := by
    rintro _ ⟨x,⟨hx,i,hi,hix⟩,rfl⟩
    rcases lt_or_ge ‖x‖ r with h0|h0
    · left
      apply mem_smul_set.mpr
      refine ⟨T (r⁻¹ • x),⟨_,?_,rfl⟩,?_⟩
      · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
          inv_mul_lt_iff₀ hr,mul_one]
        exact h0
      rw [← map_smul,smul_inv_smul₀ hr.ne']
    right
    exact ⟨x,⟨hx,i,hi,(mul_le_mul_of_nonneg_left h0 hh.le).trans_lt hix⟩,rfl⟩
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  rw [radial_smul μ hr hm]
  apply (add_le_add le_rfl (H T hp)).trans
  rw [← add_mul,← ENNReal.ofReal_add hr.le hr.le,show r+r = ε from add_halves ε]
end P21481

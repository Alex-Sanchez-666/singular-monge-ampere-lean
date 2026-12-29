import P21481.Slab
import P21481.RadialBounds
import P21481.Transport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [Nontrivial E]

theorem boundary_cap_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    {e : E} (he : ‖e‖ = 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ S : Set E, MeasurableSet S →
      (∀ x ∈ S, ‖x-e‖ ≤ 2*r ∧ |⟪e,x-e⟫| ≤ 2*r^2) →
      rankLaw μ S ≤ ENNReal.ofReal (C*r^(Module.finrank ℝ E+1)) := by
  have hn : e ≠ 0 := norm_pos_iff.mp (by rw [he]; norm_num)
  obtain ⟨R,_,M,hR,_,hM,H⟩ := radial_local_bounds μ hn
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let V := μ.real (ball (0:E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  refine ⟨M*(5^d*V)*2,R/2,by positivity,by positivity,?_⟩
  intro r hr hr' S hm hs
  have hsub : S ⊆ closedBall e R := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    linarith [(hs x hx).1]
  have ht := slab_haar μ he hr (show 0 < 2*r^2 by positivity)
    (S:=(fun x => x+e) ⁻¹' S) (by
      intro x hx
      simpa using hs (x+e) hx)
  rw [measureReal_def,measure_preimage_add_right] at ht
  have hf := ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono (μ:=μ) hsub)
  apply (Measure.restrict_le_self (μ:=singularRadialMeasure μ) (s:=ball (0:E) 1) S).trans
  apply (H S hm hsub).2.trans
  conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hf]
  rw [← ENNReal.ofReal_mul hM.le]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left ht hM.le).trans
  change M*(5^d*V*(2*r^2)*r^(d-1)) ≤ M*(5^d*V)*2*r^(d+1)
  rw [show d+1 = 2+(d-1) by omega,pow_add]
  exact le_of_eq (by ring)
end P21481

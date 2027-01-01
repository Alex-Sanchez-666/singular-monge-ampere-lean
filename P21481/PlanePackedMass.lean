import P21481.RadialDecay
import P21481.ConePackedBall
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem plane_packed_mass (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 2) :
    ∃ c > (0:ℝ), ∀ (e : E), ‖e‖ = 1 → ∀ (n : ℕ) (A : Set E),
      singularRadialMeasure μ A ≠ ∞ →
      (∀ i : ℕ, i < n → ball ((i:ℝ) • e) (1/2) ⊆ A) →
      c * (∑ i ∈ Finset.range n, ((i:ℝ)+1)⁻¹) ≤ (singularRadialMeasure μ).real A := by
  obtain ⟨m,hm,hh⟩ := radial_decay_lower μ one_pos
  have hp : 0 < μ.real (ball (0:E) (1/2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num : (0:ℝ)<1/2)).ne' measure_ball_ne_top
  refine ⟨_,mul_pos hm hp,?_⟩
  intro e he n A hf hs
  let f := fun i : ℕ => ball ((i:ℝ) • e) (1/2)
  have hdis : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) f := by
    intro i _ j _ hij
    simpa [f] using packed_ball_disjoint (0:E) e 1 one_pos he hij
  have hsub (i : ℕ) (hi : i ∈ Finset.range n) : f i ⊆ A := hs i (Finset.mem_range.mp hi)
  have hfin (i : ℕ) (hi : i ∈ Finset.range n) :=
    ne_top_of_le_ne_top hf (measure_mono (hsub i hi))
  have hv := measureReal_mono (μ := singularRadialMeasure μ) (iUnion₂_subset hsub) hf
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball) hfin] at hv
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) hv
  intro i hi
  have hr := hh ((i:ℝ)+1) (by positivity) (f i) measurableSet_ball (by
    intro x hx
    have hb := mem_ball.mp hx
    have hn := dist_triangle x ((i:ℝ) • e) 0
    rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),he] at hn
    linarith)
  rw [hd] at hr
  have hl := ENNReal.toReal_mono (hfin i hi) hr
  have ht : μ.real (f i) = μ.real (ball (0:E) (1/2)) := by
    have heq : f i = (fun y => y + -((i:ℝ) • e)) ⁻¹' ball (0:E) (1/2) := by
      ext y
      simp [f,mem_ball,dist_eq_norm,sub_eq_add_neg]
    rw [heq,measureReal_def,measure_preimage_add_right,measureReal_def]
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hl
  rw [← ht,measureReal_def,measureReal_def]
  simpa only [show 2-1 = (1:ℕ) by rfl,pow_one,div_eq_mul_inv,mul_right_comm m _ (μ (f i)).toReal] using hl
end P21481

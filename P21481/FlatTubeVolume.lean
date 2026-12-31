import P21481.FlatTube
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem flat_tube_volume [Nontrivial E] (K : Submodule ℝ E) (ha : 0 < a) (hs : 0 < s) :
    μ.real (ball (0:E) 1) * a ^ Module.finrank ℝ K *
      s ^ (Module.finrank ℝ E - Module.finrank ℝ K) ≤ μ.real (flatTube K z a s) := by
  have h := contactTube_volume μ K ((s/(2*a)) • z) s (div_pos ha hs)
  rw [μ.addHaar_real_closedBall 0 hs.le,div_pow] at h
  refine le_trans (le_of_eq ?_) h
  rw [← mul_div_assoc,eq_div_iff (pow_pos hs _).ne']
  rw [mul_assoc _ (s ^ _) (s ^ _),← pow_add,Nat.sub_add_cancel (Submodule.finrank_le K)]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem flat_tube_in_ball {R : ℝ} (K : Submodule ℝ E) (ha : 0 < a) (hs : 0 < s)
    (hz : ‖z‖ + a + s < R) : flatTube K z a s ⊆ ball (0:E) R := by
  intro x hx
  obtain ⟨b,hb,v,hv,he⟩ := contactTube_coordinates hx
  rw [smul_smul,show 2*(a/s)*(s/(2*a)) = 1 by field_simp,one_smul] at he
  have hw : ‖(a/s) • (v:E)‖ ≤ a := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ a/s)]
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a/s)).trans_eq (div_mul_cancel₀ _ hs.ne')
  rw [mem_ball_zero_iff,he]
  exact (norm_add_le _ _).trans_lt (by linarith [norm_add_le b z,mem_closedBall_zero_iff.mp hb])
end P21481

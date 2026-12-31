import P21481.RadialTraceDerivative
import P21481.RadialLinearSolution
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The modes lemma on the punctured space, with the classical spherical
harmonic theorem as an explicit phase-one input. -/
theorem modes_lemma (hd : 1 < Module.finrank ℝ E)
    (spec : SphericalHarmonicSeparation E) {Z : E → ℝ}
    (hs : RadialLinearSolution Z) {C : ℝ}
    (hz : ∀ x ≠ (0:E), |Z x| ≤ C*‖x‖^(1+(Module.finrank ℝ E:ℝ)⁻¹)) :
    ∀ x ≠ (0:E), Z x = 0 := by
  obtain ⟨F,G,H,V,hF,cG,cH,hG,hH,hV,he⟩ := hs
  have hb := radial_trace_bound hF (abs_nonneg C)
    (κ := 1+(Module.finrank ℝ E:ℝ)⁻¹)
    (fun x hx => (hz x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
  have hf (r : ℝ) (hr : 0 < r) : F r = 0 := by
    by_contra hn
    obtain ⟨j,L,hl,h⟩ := spec _ hn
    apply hl
    refine projected_mode_vanish hd j L (V := V)
      (radial_trace_derivative cG hG) (radial_trace_derivative cH hH)
      (fun s h' => h _ _ (hV s h')) ?_ hb r hr
    intro s h'
    ext θ
    exact he s h' θ
  intro x hx
  have hp := norm_pos_iff.mpr hx
  let θ : sphere (0:E) 1 := ⟨‖x‖⁻¹ • x,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']⟩
  have hθ : ‖x‖ • (θ:E) = x := smul_inv_smul₀ hp.ne' x
  have ht := hF ‖x‖ hp θ
  rw [hf _ hp,hθ] at ht
  exact ht.symm

end P21481

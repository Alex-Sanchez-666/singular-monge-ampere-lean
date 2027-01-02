import P21481.ModesLemma

namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The equation is imposed only off zero. The global growth bound fixes
the remaining value without assuming continuity at the origin. -/
theorem modes_global (hd : 1 < Module.finrank ℝ E)
    (spec : SphericalHarmonicSeparation E) {Z : E → ℝ}
    (hs : RadialLinearSolution Z) {C : ℝ}
    (hz : ∀ x : E, |Z x| ≤ C*‖x‖^(1+(Module.finrank ℝ E:ℝ)⁻¹)) :
    Z = 0 := by
  funext x
  change Z x = 0
  by_cases hx : x = 0
  · subst x
    have h := hz 0
    have hp : (1+(Module.finrank ℝ E:ℝ)⁻¹) ≠ 0 := by positivity
    rw [norm_zero, Real.zero_rpow hp, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  exact modes_lemma hd spec hs (C := C) (fun y _ => hz y) x hx

end P21481

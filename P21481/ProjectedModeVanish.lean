import P21481.HarmonicModeVanish
namespace P21481
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem projected_mode_vanish {d : ℕ} (hd : 1 < d) (j : ℕ) (L : X →L[ℝ] ℝ)
    {F G H V : ℝ → X} {C : ℝ}
    (hf : ∀ r > 0, HasDerivAt F (G r) r)
    (hg : ∀ r > 0, HasDerivAt G (H r) r)
    (hv : ∀ r > 0, L (V r) = -((j:ℝ)*(j+(d:ℝ)-2))*L (F r))
    (he : ∀ r > 0, ((d:ℝ)*r^2) • H r + ((d-1:ℝ)*r) • G r + V r = 0)
    (hc : ∀ r > 0, ‖F r‖ ≤ C*r^(1+(d:ℝ)⁻¹)) :
    ∀ r > 0, L (F r) = 0 := by
  refine harmonic_mode_vanish hd j (f := L ∘ F) (g := L ∘ G) (h := L ∘ H)
    (C := ‖L‖*C) (fun r hr => L.hasFDerivAt.comp_hasDerivAt r (hf r hr))
    (fun r hr => L.hasFDerivAt.comp_hasDerivAt r (hg r hr)) ?_ ?_
  · intro r hr
    have hh := congrArg L (he r hr)
    simp only [map_add,map_smul,smul_eq_mul,hv r hr,map_zero] at hh
    simp only [Function.comp_apply]
    linarith
  · intro r hr
    rw [Function.comp_apply,← Real.norm_eq_abs,mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc r hr) (norm_nonneg _))

end P21481

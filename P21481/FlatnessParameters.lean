import P21481.FlatnessDecay
namespace P21481

theorem flatness_parameters {C c δ K : ℝ} (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ)
    (hK : 0 < K) :
    ∃ q > (0:ℝ), q ≤ 1/2 ∧ q^2 ≤ c ∧ C*q ≤ 1/4 ∧
    ∃ M ≥ (1:ℝ), 8*K ≤ M ∧ 2*C ≤ M*q^3 ∧
    ∃ ρ > (0:ℝ), (M+1)*ρ ≤ δ := by
  let q := min (1/2:ℝ) (min c (1/4/C))
  have hq : 0 < q := by unfold q; positivity
  have h1 : q ≤ 1/2 := min_le_left _ _
  have h2 : q ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : q ≤ 1/4/C := (min_le_right _ _).trans (min_le_right _ _)
  let M := 1 + 8*K + 2*C/q^3
  have hm : 1 ≤ M := by unfold M; linarith [show 0 < 2*C/q^3 by positivity]
  refine ⟨q,hq,h1,by nlinarith,by linarith [(le_div_iff₀ hC).mp h3],M,hm,?_,?_,
    δ/(M+1),by positivity,le_of_eq (mul_div_cancel₀ _ (by positivity))⟩
  · unfold M
    linarith [show 0 < 2*C/q^3 by positivity]
  rw [← div_le_iff₀ (by positivity)]
  unfold M
  linarith

end P21481

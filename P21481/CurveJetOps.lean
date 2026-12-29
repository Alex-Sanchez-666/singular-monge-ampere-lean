import P21481.CurveJet
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

theorem curveJet_smul {g p : ℝ → ℝ} {q : ℝ} {y r : ℝ → E} {s : E}
    (hg : CurveJet g p q) (hy : CurveJet y r s) :
    CurveJet (fun t => g t • y t) (fun t => g t • r t + p t • y t)
      ((g 0 • s + p 0 • r 0) + (p 0 • r 0 + q • y 0)) := by
  constructor
  · filter_upwards [hg.1,hy.1] with t ht hu
    exact ht.smul hu
  exact (hg.1.self_of_nhds.smul hy.2).add (hg.2.smul hy.1.self_of_nhds)

theorem curveJet_level {y r : ℝ → E} {s : E} (h : CurveJet y r s) {ρ : E → ℝ}
    (hs : ContDiffAt ℝ ∞ ρ (y 0)) (he : ∀ᶠ t in 𝓝 (0:ℝ), ρ (y t) = 0) :
    lineFirst ρ (y 0) (r 0) = 0 ∧ lineSecond ρ (y 0) (r 0) + lineFirst ρ (y 0) s = 0 := by
  have ht := h.1.self_of_nhds
  have h1 : CurveJet (fun t => ρ (y t)) (fun t => fderiv ℝ ρ (y t) (r t))
      (lineSecond ρ (y 0) (r 0) + lineFirst ρ (y 0) s) := by
    constructor
    · filter_upwards [h.1,ht.continuousAt.eventually
        ((hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp))] with t hy hd
      exact (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hy
    have hd := ((hs.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt 0 ht).clm_apply h.2
  have h2 : CurveJet (fun _ => (0:ℝ)) (fun _ => 0) 0 :=
    ⟨Eventually.of_forall fun t => hasDerivAt_const t _,hasDerivAt_const 0 _⟩
  exact curveJet_unique h1 h2 he
end P21481

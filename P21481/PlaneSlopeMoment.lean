import P21481.PlaneKernelEnvelope
open MeasureTheory
namespace P21481
noncomputable section

def planeA (q : ℝ → ℝ) (P : ℝ) := -(∫ p, deriv (planeK (P^2)) p * q p)

theorem plane_slope_moment {P B C : ℝ} (hp : 0 < P) (hb : 0 < B) (hc : 1 ≤ C)
    {q : ℝ → ℝ} (hq : Measurable q)
    (hg : ∀ p, |q p|/B ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    Integrable (fun p => deriv (planeK (P^2)) p * q p) ∧
    |planeA q P| ≤ 96*(C*B)/P := by
  have hc' : 0 < C := by linarith
  unfold planeA
  rw [abs_neg]
  refine plane_kernel_envelope hp (by positivity) hq.aestronglyMeasurable ?_
  intro p
  let t := (P+|p|)/P
  have ht : 1 ≤ t := (one_le_div hp).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have hs : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  apply ((div_le_iff₀ hb).mp (hg p)).trans
  change C*t*Real.sqrt t*B ≤ C*B*t^2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (mul_nonneg hc'.le (by linarith))) hb.le).trans_eq (by ring)
end
end P21481

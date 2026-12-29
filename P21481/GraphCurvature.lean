import P21481.EdgeVelocity
import P21481.AmplitudeNorm
import P21481.EdgeAmplitude
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem graph_curvature {u p d β a ε c M A : ℝ} (v : E)
    (hu : 0 < u) (hc : 0 < c) (hd : c*‖v‖^2 ≤ -d)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hsmall : u ≤ c*ε^2) (ht : u^β ≤ ε)
    (hM : 0 < M) (hA : 0 ≤ A) (hs : 4*M*ε ≤ A*a*(1-a))
    (L : (E × ℝ) →L[ℝ] ℝ) (B : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)
    (hl : ‖L‖ ≤ M) (hB : ‖B‖ ≤ M) :
    let y := (v,p*β*u^(β-1))
    let z : E × ℝ := (0,d*β*u^(β-1)+p*β*(p*(β-1)*u^(β-1-1)))
    (d*a*u^(a-1)+p*a*(p*(a-1)*u^(a-1-1)))*A +
      2*(p*a*u^(a-1))*L y + u^a*(B y y + L z) ≤ 0 := by
  intro y z
  have hd' : d ≤ 0 := neg_nonneg.mp (le_trans (by positivity) hd)
  have hx := mul_nonpos_of_nonneg_of_nonpos hu.le hd'
  have hx' := sub_nonneg.mpr (hx.trans (sq_nonneg p))
  obtain ⟨h1,h2⟩ := edge_velocity (p:=p) hu hd' hb hb' ht
  have hy : u^2*‖y‖^2 ≤ ε^2*(p^2-u*d) := by
    simp only [y,Prod.norm_def,Real.norm_eq_abs]
    rcases le_total ‖v‖ |p*β*u^(β-1)| with h|h
    · rw [max_eq_right h,sq_abs]
      exact h1
    rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ u*‖v‖^2 by positivity),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ u*ε^2 by positivity),sq_nonneg (ε*p)]
  have hz : u^2*‖z‖ ≤ ε*(p^2-u*d) := by
    simp only [z,Prod.norm_def,norm_zero,Real.norm_eq_abs]
    rw [max_eq_right (abs_nonneg _)]
    exact h2
  obtain ⟨hr,hs'⟩ := amplitude_norm_bound hM he he' hx' L B hl hB y z hy hz
  exact amplitude_curvature hu hA hd' (amplitude_error ha ha' hu hd' he hM hs hr hs')
end P21481

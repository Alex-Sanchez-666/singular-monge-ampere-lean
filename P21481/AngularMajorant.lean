import P21481.WeightedSmooth
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

omit [FiniteDimensional ℝ E] in
theorem angular_uniform_bound {K : Set E} {q : E → ℝ} {β : ℝ} (a : ℕ)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContinuousOn k W)
    (hp : ∀ z ∈ W, 0 ≤ k z) (hK : IsCompact K) (hi : K ⊆ W)
    (hb : 0 ≤ β) (hb' : β < 1)
    (hq : ∀ z ∈ W, q z < 1)
    (hr : ∀ z ∈ W, ∀ r ∈ Ioo (0:ℝ) 1, q (r • z) = r^2*q z)
    (he : ∀ z ∈ W, z ∉ K → k z = (1-q z)^(-β)) :
    ∃ L : ℝ, ∀ z ∈ W, angularIntegral a k z ≤ L := by
  obtain ⟨B,hB⟩ := hK.bddAbove_image (hk.mono hi)
  have h1 : IntervalIntegrable (fun x : ℝ => x^(-β)) volume 1 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun x : ℝ => (1-x)^(-β)) volume 0 1 := by
    simpa only [sub_self,sub_zero] using h1.comp_sub_left 1
  have h3 : IntervalIntegrable (fun _ : ℝ => max B 0) volume 0 1 := intervalIntegrable_const
  refine ⟨∫ r : ℝ in 0..1, max B 0 + (1-r)^(-β),?_⟩
  intro z hz
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (weighted_integrable (a-1) hc h0 hz hk) (h3.add h2)
  intro r h
  have hm := segment_mem_domain hc h0 hz (show r ∈ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le zero_le_one]
    exact ⟨h.1.le,h.2.le⟩)
  have hpos := sub_pos.mpr h.2
  refine (mul_le_of_le_one_left (hp _ hm) (pow_le_one₀ h.1.le h.2.le)).trans ?_
  by_cases hmem : r • z ∈ K
  · have h4 : k (r • z) ≤ B := hB (mem_image_of_mem _ hmem)
    exact h4.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  rw [he _ hm hmem,hr z hz r h]
  have h5 : r^2*q z ≤ r :=
    (mul_le_of_le_one_right (sq_nonneg _) (hq z hz).le).trans (by nlinarith [h.1,h.2])
  exact (Real.rpow_le_rpow_of_nonpos hpos (sub_le_sub_left h5 1) (neg_nonpos.mpr hb)).trans
    (le_add_of_nonneg_left (le_max_right _ _))
end P21481

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Basic
import P21481.Cutoff
open Filter Topology Asymptotics
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem derivative_of_sections {D : Set E} {u : E → ℝ} {d : ℕ} (hd : 0 < d)
    {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T)
    (sections : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ sectionAt D u t, ‖p‖ ^ (d+1) ≤ A * t)
    (hD : D ∈ 𝓝 (0:E)) (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z)
    (hs : ∀ᶠ x in 𝓝 (0:E), (slopes D u x).Nonempty) :
    HasFDerivAt u (0 : E →L[ℝ] ℝ) 0 := by
  have h := rates_near_zero hd hA hT sections hD hu hn
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  let q := 1 / (d:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hc' : Continuous (fun x : E => A ^ q * ‖x‖ ^ q) :=
    continuous_const.mul ((Real.continuous_rpow_const hq.le).comp continuous_norm)
  have he : ∀ᶠ x in 𝓝 (0:E), A ^ q * ‖x‖ ^ q < c :=
    hc'.continuousAt.eventually (gt_mem_nhds (by simpa [Real.zero_rpow hq.ne'] using hc))
  filter_upwards [hD, h, hs, he] with x hx hr hnon hsmall
  obtain ⟨y,hy⟩ := hnon
  simp only [zero_add, hu, sub_zero, zero_apply, Real.norm_eq_abs,
    abs_of_nonneg (hn x hx)]
  refine (hr y hy).2.trans ?_
  rw [Real.rpow_add_of_nonneg (norm_nonneg x) (by norm_num) hq.le, Real.rpow_one]
  exact (mul_left_comm _ _ _).le.trans (by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hsmall.le (norm_nonneg x))

end P21481

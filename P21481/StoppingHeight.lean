import P21481.FiberMinimum
import P21481.TiltedValue
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fiber_interpolate {D : Set E} {u : E → ℝ} {a w : E} {v h : ℝ}
    (ha : a ∈ sectionAt D u 1) (hw : a + w ∈ sectionAt D u v)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    a + h • w ∈ sectionAt D u (1 + h*(v-1)) := by
  intro z hz
  have H := hw z hz
  rw [inner_add_left] at H
  rw [inner_add_left,real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left H hh,
    mul_le_mul_of_nonneg_left (ha z hz) (sub_nonneg.mpr hh1)]

theorem stopping_height [FiniteDimensional ℝ E] (F : Submodule ℝ E) {D : Set E}
    {u : E → ℝ} {a : E} {M r : ℝ} (hf : ∃ e : E, e ∈ F ∧ ‖e‖ = 1)
    (hk : IsCompact D) (hn : ∀ z ∈ D, 0 ≤ u z)
    (ha : a ∈ sectionAt D u 1) (hc : ‖a‖ ≤ r) (hM : 3*r < M)
    (ho : sectionAt D u 1 ⊆ closedBall a r) :
    ∃ (v : ℝ) (e : E), 2 < v ∧ e ∈ F ∧ ‖e‖ = 1 ∧ a + M • e ∈ sectionAt D u v ∧
      (∀ w ∈ F, a + w ∈ sectionAt D u v → ‖w‖ ≤ M) ∧
      ∀ h ≥ (1:ℝ), ∀ w ∈ F, M ≤ ‖w‖ → a + w ∈ sectionAt D u h → v ≤ h := by
  obtain ⟨v,e,_,he,he1,hmem,hmin⟩ := fiber_minimum (M:=M) (a:=a) F hf hk hn
  obtain ⟨x,hx,hlt⟩ := tilted_witness he1 hc hM hn ho
  have hv : 2 < v := by
    have h := hmem x hx
    rw [inner_add_left,real_inner_smul_left] at h
    unfold tiltedValue at hlt
    linarith
  have hp : 0 < M := by linarith [norm_nonneg a]
  have haux (h : ℝ) (hh : 1 ≤ h) (w : E) (hw : w ∈ F) (hm : M ≤ ‖w‖)
      (hy : a+w ∈ sectionAt D u h) : v ≤ 1 + (M/‖w‖)*(h-1) := by
    have hw0 := hp.trans_le hm
    have hq := (div_le_one hw0).mpr hm
    have hq0 := (div_pos hp hw0).le
    apply hmin _ (by nlinarith) (‖w‖⁻¹ • w) (F.smul_mem _ hw)
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hw0.ne']
    rw [smul_smul,← div_eq_mul_inv]
    exact fiber_interpolate ha hy hq0 hq
  refine ⟨v,e,hv,he,he1,hmem,?_,?_⟩
  · intro w hw hy
    by_contra! h
    have hu := haux v (by linarith) w hw h.le hy
    nlinarith [(div_lt_one (hp.trans h)).mpr h]
  intro h hh w hw hm hy
  have hu := haux h hh w hw hm hy
  nlinarith [(div_le_one (hp.trans_le hm)).mpr hm]
end P21481

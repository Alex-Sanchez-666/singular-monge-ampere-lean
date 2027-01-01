import P21481.PlaneUnitSecant
import P21481.PlaneSectionClip
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

theorem plane_section_witness [FiniteDimensional ℝ E] (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hn : ∀ x, 0 ≤ f x) (X : ℝ → E)
    (hl : ∀ s : ℝ, Tendsto (fun t => f (s • X t)/t) atTop (𝓝 (s^2))) :
    ∃ y : ℝ → E, (∀ᶠ t in atTop, y t ∈ sectionAt univ f t) ∧
      Tendsto (fun t => ⟪y t,X t⟫/t) atTop (𝓝 2) := by
  let z := fun t => gradient f (X t)
  have hz (t) : z t ∈ slopes univ f (X t) :=
    gradient_slope isOpen_univ hc (mem_univ _) (hd _)
  have hq : Tendsto (fun t => ⟪z t,X t⟫/t) atTop (𝓝 2) := by
    apply plane_unit_secant hl
    filter_upwards [eventually_gt_atTop 0] with t ht
    intro s
    have h := hz t (s • X t) (mem_univ _)
    rw [inner_sub_right,real_inner_smul_right] at h
    rw [one_smul]
    field_simp
    linarith
  let m := fun t => max 1 ((⟪z t,X t⟫ - f (X t))/t)
  have hm : Tendsto m atTop (𝓝 1) := by
    have h := hq.sub (hl 1)
    simp only [one_smul,one_pow,show (2:ℝ)-1=1 by norm_num] at h
    simp only [m,sub_div]
    simpa only [max_self] using (tendsto_const_nhds (x := (1:ℝ))).max h
  refine ⟨fun t => (m t)⁻¹ • z t,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact plane_section_clip hn (hz t) ht
  simp only [real_inner_smul_left,mul_div_assoc]
  simpa using (hm.inv₀ one_ne_zero).mul hq
end P21481

import P21481.PowerCurvature
import P21481.LineJet
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}

theorem concave_power_of_lines (hg : 0 ≤ γ) (hc : Convex ℝ W)
    (hp : ∀ w ∈ W, 0 < f w) (hd : LineJet W f p q)
    (hb : ∀ w ∈ W, ∀ v, (1+γ)*(p w v)^2 ≤ f w*q w v) :
    ConcaveOn ℝ W (fun w => f w ^ (-γ)) := by
  refine ⟨hc,?_⟩
  intro x hx y hy s t hs ht hst
  let u := fun r : ℝ => x + r • (y-x)
  have hu : ∀ r ∈ Icc (0:ℝ) 1, u r ∈ W := by
    intro r hr
    have hh := hc hx hy (sub_nonneg.mpr hr.2) hr.1 (by ring : 1-r+r=1)
    rwa [show u r = (1-r) • x + r • y by unfold u; module]
  have h := negative_power_concave (g:=fun r => f (u r))
    (p:=fun r => p (u r) (y-x)) (q:=fun r => q (u r) (y-x)) hg (convex_Icc 0 1)
    (fun r hr => hp _ (hu r hr))
    (fun r hr => (hd x (y-x) r (hu r hr)).1)
    (fun r hr => (hd x (y-x) r (hu r hr)).2)
    (fun r hr => hb _ (hu r hr) (y-x))
  have hxy := h.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    hs ht hst
  have he : u t = s • x + t • y := by
    rw [eq_sub_of_add_eq hst]
    unfold u
    module
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,he,
    show u 0 = x by simp [u],show u 1 = y by simp [u]] using hxy
end P21481

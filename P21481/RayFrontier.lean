import P21481.RayClosure
import P21481.RayScale
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

open Filter Topology

theorem rayDomain_short (a : ℕ) (hy : 0 < ⟪e,y⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t • y ∈ rayDomain e a := by
  have h : ContinuousAt (fun t : ℝ => ‖t^(a+3) • rayF e a y‖) 0 := by fun_prop
  have hl := h.continuousWithinAt (s := Ioi (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,hl.eventually
    (gt_mem_nhds (show ‖(0:ℝ)^(a+3) • rayF e a y‖ < 1 by simp))] with t ht hn
  change 0 < t at ht
  refine ⟨by rw [real_inner_smul_right]; exact mul_pos ht hy,?_⟩
  rw [rayF_scale a ht]
  exact hn

theorem rayDomain_frontier (a : ℕ) (he : ‖e‖ = 1) : (0:E) ∈ frontier (rayDomain e a) := by
  rw [frontier,(rayDomain_open e a).interior_eq]
  have h : Tendsto (fun t : ℝ => t • e) (𝓝[>] 0) (𝓝 (0:E)) := by
    have hc : Continuous (fun t : ℝ => t • e) := by fun_prop
    have ht := hc.continuousWithinAt (s:=Ioi 0) (x:=(0:ℝ))
    change Tendsto (fun t : ℝ => t • e) (𝓝[>] 0) (𝓝 ((0:ℝ) • e)) at ht
    rwa [zero_smul] at ht
  refine ⟨mem_closure_of_tendsto h (rayDomain_short a (by simp [he] : 0 < ⟪e,e⟫)),?_⟩
  intro hz
  have := hz.1
  simp at this
end P21481

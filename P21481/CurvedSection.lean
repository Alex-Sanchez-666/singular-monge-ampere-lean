import P21481.GaugeSquare
import P21481.ScalarImplicit
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

/-- Local defining functions with outward transverse radial direction and
positive second fundamental form on the tangent space. -/
def CurvedSection (W : Set E) : Prop :=
  ∀ y ∈ frontier W, ∃ ρ : E → ℝ, ContDiffAt ℝ ∞ ρ y ∧
    (∀ᶠ z in 𝓝 y, z ∈ frontier W → ρ z = 0) ∧ 0 < lineFirst ρ y y ∧
    ∀ u : E, u ≠ 0 → lineFirst ρ y u = 0 → 0 < lineSecond ρ y u

variable [CompleteSpace E]

theorem smooth_gauge_at (hc : Convex ℝ W) (h0 : W ∈ 𝓝 0) (hW : CurvedSection W)
    (hx : 0 < gauge W x) : ContDiffAt ℝ ∞ (gauge W) x := by
  let g := fun z => (gauge W z)⁻¹
  have hg : ContinuousAt g x := (continuous_gauge hc h0).continuousAt.inv₀ hx.ne'
  have hy := radialPoint_frontier hc h0 hx
  obtain ⟨ρ,hs,he,hp,_⟩ := hW _ hy
  have hm : ContinuousAt (radialPoint W) x := hg.smul continuousAt_id
  let F := fun p : E × ℝ => ρ (p.2 • p.1)
  have hf : ContDiffAt ℝ ∞ F (x,g x) := by
    exact hs.comp (f:=fun p : E × ℝ => p.2 • p.1) (x,g x) (contDiffAt_snd.smul contDiffAt_fst)
  have hsample : ∀ᶠ z in 𝓝 x, F (z,g z) = F (x,g x) := by
    filter_upwards [hm.eventually he,(continuous_gauge hc h0).continuousAt.eventually
      (eventually_gt_nhds hx)] with z hz hz'
    exact (hz (radialPoint_frontier hc h0 hz')).trans (he.self_of_nhds hy).symm
  have hd : HasDerivAt (fun t => F (x,t)) (lineFirst ρ (radialPoint W x) x) (g x) := by
    have ht := (hasDerivAt_id' (g x)).smul_const x
    simpa only [one_smul,F,Function.comp_def,lineFirst] using
      (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (g x) ht rfl
  have hn : lineFirst ρ (radialPoint W x) x ≠ 0 := by
    intro h
    unfold lineFirst at h hp
    rw [show radialPoint W x = g x • x from rfl,map_smul] at hp
    change fderiv ℝ ρ (g x • x) x = 0 at h
    simp [h] at hp
  have hh := (smooth_scalar_solution hf hg hsample hd hn).inv (inv_ne_zero hx.ne')
  rw [show g⁻¹ = gauge W from funext fun z => inv_inv _] at hh
  exact hh
end P21481

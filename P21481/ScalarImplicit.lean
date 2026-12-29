import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}
variable [CompleteSpace E]

theorem smooth_scalar_solution {F : E × ℝ → ℝ} {g : E → ℝ} {d : ℝ}
    (hf : ContDiffAt ℝ ∞ F (x,g x)) (hg : ContinuousAt g x)
    (he : ∀ᶠ z in 𝓝 x, F (z,g z) = F (x,g x))
    (hd : HasDerivAt (fun t => F (x,t)) d (g x)) (hn : d ≠ 0) :
    ContDiffAt ℝ ∞ g x := by
  let L := fderiv ℝ F (x,g x) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have h1 := (hasDerivAt_const (g x) x).prodMk (hasDerivAt_id' (g x))
  have h2 := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (g x) h1 rfl
  have hL : L 1 = d := h2.unique hd
  have hi : L.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 d hn),?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change d*t = L t
    simpa [hL,mul_comm] using (L.map_smul t (1:ℝ)).symm
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hf.contDiffAt_implicitFunction hne hi).congr_of_eventuallyEq
  have hh : ContinuousAt (fun z => (z,g z)) x := continuousAt_id.prodMk hg
  filter_upwards [he,hh.eventually (hf.eventually_apply_eq_iff_implicitFunction hne hi)]
    with z hz hz'
  exact (hz'.mp hz).symm
end P21481

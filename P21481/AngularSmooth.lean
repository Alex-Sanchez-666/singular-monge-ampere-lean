import P21481.AngularSupport
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff

theorem angularPotential_smooth (e : E) (l a : ℕ) (hw : IsOpen W)
    (hs : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (angularPotential e l a f) (sectionCone e W) := by
  intro z hz
  have hb : ContDiffAt ℝ ∞ (fun p => ⟪e,p⟫) z :=
    (innerSL ℝ e).contDiff.contDiffAt
  have hi := hb.inv hz.1.ne'
  have hc : ContDiffAt ℝ ∞ (sectionAngle V e) z :=
    hi.smul V.orthogonalProjectionOnto.contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (rayMono e l a) z :=
    (((contDiff_norm_sq ℝ).contDiffAt).pow l).mul (hi.pow a)
  exact (h1.mul ((hs.contDiffAt (hw.mem_nhds hz.2)).comp z hc)).contDiffWithinAt

theorem angularRank_smooth (e : E) (l a : ℕ) (hw : IsOpen W)
    (hs : ContDiffOn ℝ ∞ f W) (hf : ∀ w ∈ W, HasFDerivAt f (innerSL ℝ (D w)) w) :
    ContDiffOn ℝ ∞ (angularRank e l a f D) (sectionCone e W) := by
  have h := angularPotential_smooth e l a hw hs
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen (sectionCone_open e hw)).mp h).2
  have hg : ContDiffOn ℝ ∞ (gradient (angularPotential e l a f)) (sectionCone e W) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hd
  apply hg.congr
  intro z hz
  have hh : HasGradientAt (angularPotential e l a f) (angularRank e l a f D z) z :=
    angularPotential_deriv l a hz.1 (hf _ hz.2)
  exact hh.gradient.symm
end P21481

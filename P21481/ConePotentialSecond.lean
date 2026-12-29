import P21481.AngularPotentialSecond
import P21481.ConeShape
import P21481.EdgeJet
import P21481.JetOperations
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem conePotential_second {k : V → ℝ} (l a : ℕ) (τ : ℝ)
    (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hy : y ∈ sectionCone e W) (v : E) :
    let w := sectionAngle V e y
    let u := angleDerivative V e y v
    let f := coneFactor a τ k
    let g := angularIntegral a k
    lineSecond (angularPotential e l a f) y v =
      rayMono e l a y * (f w * radialRatio e l a y v +
        2*(rayLog e l a y v - ⟪e,v⟫/⟪e,y⟫)*(τ*lineFirst g w u) + τ*lineSecond g w u) := by
  intro w u f g
  have hf := coneFactor_smooth a τ ho hc h0 hk
  have hg := angularIntegral_smooth a ho hc h0 hk
  obtain ⟨h1,h2⟩ := jet_unique ho (smooth_line_jet ho hf)
    (affine_jet (smooth_line_jet ho hg) 1 τ) (fun _ _ => rfl) hy.2 u
  have h := angularPotential_second l a hy.1 (hf.contDiffAt (ho.mem_nhds hy.2)) v
  dsimp only at h
  unfold u at h1 h2
  rw [h1,h2] at h
  exact h
end P21481

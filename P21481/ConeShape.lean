import P21481.ConePositive
import P21481.AngularSmooth
import P21481.RankStrict
import P21481.SectionTransport
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {τ : ℝ} {d : ℕ}

theorem coneFactor_smooth (a : ℕ) (τ : ℝ) (hw : IsOpen W) (hc : Convex ℝ W)
    (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W) :
    ContDiffOn ℝ ∞ (coneFactor a τ k) W := by
  exact contDiffOn_const.add (contDiffOn_const.mul (angularIntegral_smooth a hw hc h0 hk))

theorem cone_shape_reduction (hd : 2*l = d+(a+1)) (hl : a+1 < l)
    (ha : 0 < a) (ht : 0 < τ) (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hw : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w) (hb : ∀ M : ℝ, IsClosed {w ∈ W | k w ≤ M})
    (h1 : ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)))
    (h2 : ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k)))) :
    let H := angularPotential e l a (coneFactor a τ k)
    let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
    let C := sectionCone e W
    let X := rankSublevel C F
    (∀ z ∈ C, ∀ y ∈ insert 0 C, y ≠ z → H z + ⟪F z,y-z⟫ < H y) ∧
      ContDiffOn ℝ ∞ F C ∧ Convex ℝ X ∧ StrictConvex ℝ (closure X) := by
  intro H F C X
  have hf := fun w h => coneFactor_deriv a τ (w:=w) h hw hc h0 hk
  have hs := angularRank_smooth e l a hw (coneFactor_smooth a τ hw hc h0 hk) hf
  have hg := fun w h => coneFactor_positive a ht hc h0 hp (w:=w) h
  have hsq := angularRank_strict he ho ha hl hg h1
    (fun _ h => coneSize_positive ha ht hw hc h0 hk hp h) h2
  obtain ⟨hF,_,hcl⟩ := conePotential_sublevel hd (by omega) ha ht he ho hw hc h0 hk hp hb
  refine ⟨fun _ hz _ hy hn => angular_support (l:=l) ha (by omega) hg h1 hw hf hz hy hn,
    hs,rankSublevel_convex hsq,?_⟩
  have hopen := sectionCone_open e hw
  exact rankSublevel_strict (by omega : 0 < d) hopen (fun _ h _ hr => sectionCone_smul h hr)
    hF (fun _ h => hs.continuousOn.continuousAt (hopen.mem_nhds h)) hcl hsq
end P21481

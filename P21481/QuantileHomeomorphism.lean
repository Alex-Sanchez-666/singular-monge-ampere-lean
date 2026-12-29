import P21481.QuantileSingleton
import P21481.RankImage
import P21481.MedianFiber
import P21481.FullSupport
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}


def QuantileHomeomorphism (u : E → ℝ) (S X : Set E) : Prop :=
  ∃ H : S ≃ₜ X, (∀ x, (H x : E) = gradient u x) ∧
    (∀ y, (H.symm y : E) = gradient (dualBall u) y)

theorem quantile_homeomorphism_of_image (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : ∀ x ∈ ball (0:E) 1, slopes (ball 0 1) u x = {gradient u x})
    (hF : ContinuousOn (gradient (dualBall u)) X)
    (hdual : ∀ y ∈ X, gradient (dualBall u) y ∈ ball (0:E) 1 ∧
      slopes univ (dualBall u) y = {gradient (dualBall u) y})
    {S : Set E} (hr : gradient (dualBall u) '' X = S) :
    QuantileHomeomorphism u S X := by
  have hleft (y : E) (hy : y ∈ X) : gradient u (gradient (dualBall u) y) = y := by
    obtain ⟨hx,he⟩ := hdual y hy
    have hs := (dual_pair_iff (y:=y) hc hx).mp (by simp [he])
    rw [hQ _ hx,mem_singleton_iff] at hs
    exact hs.symm
  have hS (x : E) (hx : x ∈ S) :
      x ∈ ball (0:E) 1 ∧ gradient u x ∈ X ∧ gradient (dualBall u) (gradient u x) = x := by
    rw [← hr] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [hleft y hy]
    exact ⟨(hdual y hy).1,hy,rfl⟩
  have hcont := continuous_gradient_singletons isOpen_ball hc
    (show S ⊆ ball (0:E) 1 from fun x hx => (hS x hx).1)
    (fun x hx => ⟨_,hQ x (hS x hx).1⟩)
  have him (y : E) (hy : y ∈ X) : gradient (dualBall u) y ∈ S := by
    rw [← hr]
    exact ⟨y,hy,rfl⟩
  let H : S ≃ₜ X := {
    toFun := fun x => ⟨gradient u x,(hS _ x.property).2.1⟩
    invFun := fun y => ⟨gradient (dualBall u) y,him _ y.property⟩
    left_inv := fun x => Subtype.ext (hS _ x.property).2.2
    right_inv := fun y => Subtype.ext (hleft _ y.property)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp hF).subtype_mk _ }
  exact ⟨H,fun _ => rfl,fun _ => rfl⟩
end P21481

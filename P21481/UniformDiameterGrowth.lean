import P21481.UniformThinTest
import P21481.ChartDiameterLimit
import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

theorem uniform_diameter_growth {d : ℕ} [NeZero d] (k : Fin d)
    {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {B : ℝ} (hb : 0 < B)
    (hm : ∀ X ∈ lateFamily U s, k.val ≤ longDimension X)
    (hr : ∀ X ∈ lateFamily U s, longDimension X = k.val →
      ∀ v, (X v : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype ''
        closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹))
    (hk : 0 < k.val) (v : Ioi (0:ℝ)) :
    ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
      (∃ A, PhysicalChart f t A) →
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        let K := sectionAt univ f t
        Bornology.IsBounded K → closedBall a 1 ⊆ L ⁻¹' K → L ⁻¹' K ⊆ closedBall 0 B →
        p.l k / p.l 0 ≤ η → (v.val^((k.val:ℝ)+1)⁻¹)/2 ≤
          diam (sectionAt univ f (v.val*t)) / diam K := by
  apply uniform_thin_test k hs hb hm hr (fun _ f t =>
    (v.val^((k.val:ℝ)+1)⁻¹)/2 ≤ diam (sectionAt univ f (v.val*t)) / diam (sectionAt univ f t))
  intro i f t A X _ _ _ hp ha hx heq
  have ht := chart_diameter_limit hp ha v
  let W := Submodule.span ℝ (sectionDomain X)
  have hdim : 0 < Module.finrank ℝ W := hk.trans_eq heq.symm
  let : Nontrivial W := Module.finrank_pos_iff.mp hdim
  have hi : Isometry W.subtype := fun _ _ => rfl
  have hv : 0 < v.val := v.property
  have hd : diam (X v : Set E) = v.val^((k.val:ℝ)+1)⁻¹ := by
    rw [hr X hx heq v,hi.diam_image,diam_closedBall_eq _ (by positivity)]
    ring
  rw [hd] at ht
  exact (ht.eventually (eventually_ge_nhds (half_lt_self (by positivity)))).exists

end P21481

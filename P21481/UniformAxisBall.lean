import P21481.ThinAxisBall
import P21481.UniformLateTest
import P21481.LateSpanAtOne
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

theorem uniform_axis_ball {d : ℕ} [NeZero d] (k : Fin d)
    {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {B : ℝ} (hb : 0 < B)
    (hm : ∀ X ∈ lateFamily U s, k.val ≤ longDimension X)
    (hr : ∀ X ∈ lateFamily U s, longDimension X = k.val →
      (X baseHeight : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype '' closedBall 0 (1/2)) :
    ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
      (∃ A, PhysicalChart f t A) →
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        let K := sectionAt univ f t
        Bornology.IsBounded K → closedBall a 1 ⊆ L ⁻¹' K → L ⁻¹' K ⊆ closedBall 0 B →
        p.l k / p.l 0 ≤ η →
        (closedBall 0 ((1/4) * diam K) ⊆ (longPlane p.w k.val).orthogonalProjectionOnto '' K) ∧
        ∀ j < k, (1/4) * diam K ≤ B * p.l j := by
  apply uniform_late_test (U:=U) hs
  intro i f t δ A X _ _ _ hp hA hx _ hδ
  by_contra h
  simp only [not_exists,not_forall] at h
  choose L p a hbd hi ho hsmall hbad using h
  let S := fun n => sectionAt univ (f n) (t n)
  have he (n) : (A n baseHeight : Set E) = (diam (S n))⁻¹ • S n := by
    rw [(hp n).2.2.2,show baseHeight.val = 1 from rfl,mul_one]
  have hc (n) : Convex ℝ (A n baseHeight : Set E) := by
    obtain ⟨g,_,_,hg⟩ := (hp n).sections
    rw [hg]
    exact sectionAt_convex _ _ _
  have hlim : Tendsto (fun n => (p n).l k / (p n).l 0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun n => (div_pos ((p n).pos k) ((p n).pos 0)).le) hsmall
  have ht : Tendsto (fun n => A n baseHeight) atTop (𝓝 (X baseHeight)) :=
    ((continuous_eval_const baseHeight).tendsto X).comp hA
  have hdim := hm X hx
  have hball := hr X hx
  rw [longDimension,(late_span_at_one hx).2] at hdim hball
  obtain ⟨_,hgood⟩ := thin_axis_ball k L p S a hb hbd hi ho hlim he ht hc hdim hball
  obtain ⟨n,hn⟩ := hgood.exists
  exact hbad n hn

end P21481

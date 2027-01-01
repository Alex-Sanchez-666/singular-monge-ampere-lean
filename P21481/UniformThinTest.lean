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

theorem uniform_thin_test {d : ℕ} [NeZero d] (k : Fin d)
    {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {B : ℝ} (hb : 0 < B)
    (hm : ∀ X ∈ lateFamily U s, k.val ≤ longDimension X)
    (hr : ∀ X ∈ lateFamily U s, longDimension X = k.val →
      ∀ v, (X v : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype ''
        closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹))
    (P : ℕ → (E → ℝ) → ℝ → Prop)
    (h : ∀ (i : ℕ → ℕ) (f : ℕ → E → ℝ) (t : ℕ → ℝ)
      (A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)) (X : C(Ioi (0:ℝ), NonemptyCompacts E)),
      Tendsto i atTop atTop → Tendsto (fun n => t n / s (i n)) atTop atTop →
      (∀ n, f n ∈ U (i n)) → (∀ n, PhysicalChart (f n) (t n) (A n)) →
      Tendsto A atTop (𝓝 X) → X ∈ lateFamily U s →
      longDimension X = k.val → ∃ n, P (i n) (f n) (t n)) :
    ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
      (∃ A, PhysicalChart f t A) →
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        let K := sectionAt univ f t
        Bornology.IsBounded K → closedBall a 1 ⊆ L ⁻¹' K → L ⁻¹' K ⊆ closedBall 0 B →
        p.l k / p.l 0 ≤ η → P i f t := by
  apply uniform_late_test (U:=U) hs
  intro i f t δ A X hii htt hf hp hA hx _ hδ
  by_contra hbad'
  simp only [not_exists,not_forall] at hbad'
  choose L p a hbd hi ho hsmall hbad using hbad'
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
  have hball : longDimension X = k.val →
      (X baseHeight : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype '' closedBall 0 (1/2) := by
    intro heq
    simpa only [show baseHeight.val = 1 from rfl,Real.one_rpow,mul_one] using hr X hx heq baseHeight
  have heq : longDimension X = k.val := by
    rw [longDimension,(late_span_at_one hx).2] at hdim hball ⊢
    exact (thin_axis_ball k L p S a hb hbd hi ho hlim he ht hc hdim hball).1
  obtain ⟨n,hn⟩ := h i f t A X hii htt hf hp hA hx heq
  exact hbad n hn

end P21481

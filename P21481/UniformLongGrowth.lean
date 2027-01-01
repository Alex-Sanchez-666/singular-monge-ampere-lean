import P21481.LongAxisGrowth
import P21481.UniformDiameterGrowth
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

theorem uniform_long_growth {d : ℕ} [NeZero d] (k : Fin d)
    {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {B : ℝ} (hb : 0 < B)
    (hm : ∀ X ∈ lateFamily U s, k.val ≤ longDimension X)
    (hr : ∀ X ∈ lateFamily U s, longDimension X = k.val →
      ∀ v, (X v : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype ''
        closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹))
    (hk : 0 < k.val) (v : Ioi (0:ℝ)) (hv : 1 ≤ v.val) :
    ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
      (∃ A, PhysicalChart f t A) →
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        let K := sectionAt univ f t
        Bornology.IsBounded K → closedBall a 1 ⊆ L ⁻¹' K → L ⁻¹' K ⊆ closedBall 0 B →
        p.l k / p.l 0 ≤ η → Bornology.IsBounded (sectionAt univ f (v.val*t)) →
        (∃ A, PhysicalChart f (v.val*t) A) →
        ∀ (M : E ≃ₗ[ℝ] E) (r : PrincipalFrame M d) (b : E),
          let J := sectionAt univ f (v.val*t)
          closedBall b 1 ⊆ M ⁻¹' J → M ⁻¹' J ⊆ closedBall 0 B →
          (closedBall 0 ((1/4)*diam J) ⊆ (longPlane r.w k.val).orthogonalProjectionOnto '' J) ∧
          ∀ j < k, (v.val^((k.val:ℝ)+1)⁻¹/8) * p.l j ≤ B * r.l j := by
  obtain ⟨N,T,hT,η,he,hg⟩ := uniform_diameter_growth k hs hb hm hr hk v
  obtain ⟨N',T',hT',η',he',ha⟩ := uniform_axis_ball k hs hb hm (by
    intro X hx heq
    simpa only [show baseHeight.val = 1 from rfl,Real.one_rpow,mul_one] using hr X hx heq baseHeight)
  have hp : 0 < v.val := v.property
  refine ⟨max N N',max T T',hT.trans_le (le_max_left _ _),
    min η (η'/(v.val*B*B)),lt_min he (by positivity),?_⟩
  intro i hi f hf t ht hc L p a K hbd hin hout hsmall hbd' hc' M r b J hin' hout'
  have ht₁ := (mul_le_mul_of_nonneg_right (le_max_left T T') (hs i).le).trans ht
  have ht₂ := (mul_le_mul_of_nonneg_right (le_max_right T T') (hs i).le).trans ht
  have hle := le_mul_of_one_le_left ((mul_pos (zero_lt_one.trans hT) (hs i)).trans_le ht₁).le hv
  have hd := hg i (le_max_left _ _ |>.trans hi) f hf t ht₁ hc L p a hbd hin hout
    (le_min_iff.mp hsmall).1
  obtain ⟨A,hA⟩ := hc
  have hρ := section_axis_between p r k hA.2.1 hv hb ⟨hle,le_rfl⟩ hin hout hin' hout'
  have hρ' := hρ.trans ((le_div_iff₀' (by positivity : 0 < v.val*B*B)).mp (le_min_iff.mp hsmall).2)
  obtain ⟨hproj,hl⟩ := ha i ((le_max_right _ _).trans hi) f hf _ (ht₂.trans hle)
    hc' M r b hbd' hin' hout' hρ'
  exact ⟨hproj,long_axis_growth p r k (by positivity) hbd hin hd hl⟩

end P21481

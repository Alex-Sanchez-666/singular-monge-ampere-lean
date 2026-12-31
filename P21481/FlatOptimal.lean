import P21481.ConeFlatLower
import P21481.RealizeNormalDimension
import P21481.RayFrontier
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

open scoped InnerProductSpace ContDiff
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem flat_optimal (j : ℕ) (hj : 0 < j) (hd : 2*j < Module.finrank ℝ E - 1) :
    ∃ (X : Set E) (H : E → ℝ) (F : E → E) (p : E → ℝ) (c C : ℝ),
      0 < c ∧ c ≤ C ∧ RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧
      Bornology.IsBounded X ∧ StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧
      (∀ y ∈ X, c ≤ p y ∧ p y ≤ C) ∧ (0:E) ∈ frontier X ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X 0)) = j ∧
      ∀ y ∈ X, ‖y‖ ^ flatExponent (Module.finrank ℝ E) j ≤
        ‖(Submodule.span ℝ (outerNormals X 0)).orthogonalProjectionOnto y‖ := by
  obtain ⟨V,e,hn,he,ho⟩ := cone_frame (E:=E) (n:=j-1) (by omega)
  by_cases h1 : j = 1
  · subst j
    let a := Module.finrank ℝ E - 3
    have ha : 0 < a := by unfold a; omega
    have heq : Module.finrank ℝ E = a+3 := by unfold a; omega
    obtain ⟨h,hop,hcv,hb,hs,hp,⟨c,C,hc,hle,hv⟩,_,hm,_⟩ :=
      ray_realization μ ha heq he
    rw [h.2.2.2.2.2.2.1] at hm
    refine ⟨_,_,_,_,c,C,hc,hle,h,hop,hcv,hb,hs,hp.of_le le_top,hv,
      rayDomain_frontier a he,hm,?_⟩
    intro y hy
    exact (show flatExponent (Module.finrank ℝ E) 1 = flatExponent (a+3) 1 from
      congrArg (fun d => flatExponent d 1) heq).symm ▸ ray_flat_lower ha he hy
  let W := ball (0:V) 1
  have hw : IsOpen W := isOpen_ball
  have hb : Bornology.IsBounded W := isBounded_ball
  have hc : Convex ℝ W := convex_ball _ _
  have h0 : 0 ∈ W := mem_ball_self one_pos
  have hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W :=
    Or.inr ball_positive_curvature
  let n := j-1
  let l := Module.finrank ℝ E - j
  let a := l-n-2
  have hr : Module.finrank ℝ E = l+n+1 := by unfold l n; omega
  have ha : 0 < a := by unfold a l n; omega
  have hl : l = a+n+2 := by unfold a l n; omega
  have hk := hb.isCompact_closure
  have H := curved_realization_of_det μ hr hl ha he ho (by omega) hw hk hc h0 hgeom
  have D := cone_jacobian_bounds hr hn hl ha he ho hw hk hc h0 hgeom
  obtain ⟨τ,⟨hτ,dτ⟩,ht⟩ := ((H.and D).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  obtain ⟨c,C,hc',hle,h,hop,hcv,hb',hs,hp,hv,hfr,_,hm,_⟩ := hτ dτ
  rw [h.2.2.2.2.2.2.1] at hm
  refine ⟨_,_,_,_,c,C,hc',hle,h,hop,hcv,hb',hs,hp,hv,hfr,hm.trans (by omega),?_⟩
  have hlow := cone_flat_lower hr hl ha ht he ho hw hb hc h0 hgeom
  have heq : n+1 = j := by unfold n; omega
  rw [heq] at hlow
  exact hlow
end P21481

import P21481.RadialDomainComparison
import P21481.RotatedRadialEquation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem radial_order_on_spheres (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Set E} {u q : E → ℝ} {H : ℝ}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) (hc : ConvexOn ℝ S u)
    (hu : ContinuousOn u (closure S)) (hm : ∀ x ∈ S, u x ≤ H)
    (hf : ∀ x ∈ frontier S, u x = H)
    (he : ∀ A ⊆ S, MeasurableSet A → μ (slopeImage S u A) = singularRadialMeasure μ A)
    (hq : Continuous q)
    (hs : ∀ x ∈ S, ∀ y, ‖y‖ = ‖x‖ → q y ≤ q x → y ∈ S)
    (hr : ∀ x ∈ S, ∀ y, ‖y‖ = ‖x‖ → q y = q x → u y = u x)
    {x y : E} (hx : x ∈ S) (hy : ‖y‖ = ‖x‖) (hl : q y ≤ q x) : u y ≤ u x := by
  rcases hl.eq_or_lt with h|h
  · exact (hr x hx y hy h).le
  let R := (Submodule.span ℝ {x-y})ᗮ.reflection
  have hR : R x = y := Submodule.reflection_sub hy.symm
  let O := S ∩ {w | q (R w) < q w}
  have hO : IsOpen O := ho.inter (isOpen_lt (hq.comp R.continuous) hq)
  have hi : O ⊆ S := inter_subset_left
  have hj : O ⊆ R ⁻¹' S := fun w hw => hs w hw.1 _ (R.norm_map w) hw.2.le
  have hcl : MapsTo R (closure O) (closure S) :=
    MapsTo.closure (show MapsTo R O S from hj) R.continuous
  have hfr (w : E) (hw : w ∈ frontier O) : (u ∘ R) w ≤ u w := by
    have hw' := closure_mono hi hw.1
    by_cases hwS : w ∈ S
    · have hle : q (R w) ≤ q w :=
        closure_minimal (show O ⊆ {z | q (R z) ≤ q z} from fun z hz => (show q (R z) < q z from hz.2).le)
          (isClosed_le (hq.comp R.continuous) hq) hw.1
      have hn : ¬ q (R w) < q w := by
        rw [frontier,hO.interior_eq] at hw
        exact fun hh => hw.2 ⟨hwS,hh⟩
      exact (hr w hwS _ (R.norm_map w) (hle.antisymm (le_of_not_gt hn))).le
    rw [hf w ⟨hw',fun ht => hwS (interior_subset ht)⟩,Function.comp_apply]
    by_cases ht : R w ∈ S
    · exact hm _ ht
    exact (hf _ ⟨hcl hw.1,fun h1 => ht (interior_subset h1)⟩).le
  have hh := radial_domain_comparison μ hO (hb.subset hi) hi hj hc
    (hu.mono (closure_mono hi)) (hu.comp R.continuous.continuousOn hcl) hfr he
    (rotated_radial_equation μ R he) x ⟨hx,by change q (R x) < q x; rwa [hR]⟩
  simpa only [Function.comp_apply,hR] using hh

end P21481

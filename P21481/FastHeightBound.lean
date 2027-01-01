import P21481.FastDomain
import P21481.RadialNoExpandedSlopes
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : Submodule ℝ E} {D : Set E} {u : E → ℝ}
  {H : ℝ}

theorem FastDomain.height_pos (f : FastDomain μ V D u H) : 0 < H := by
  by_contra! hh
  have hz (x : E) (hx : x ∈ D) : u x = 0 :=
    ((f.bounds x hx).2.trans hh).antisymm (f.bounds x hx).1
  have hm := f.mass D (Subset.refl _) f.opened.measurableSet
  apply radial_no_expanded_slopes μ f.opened ⟨0,f.center⟩ f.bounded hm hm
    (by norm_num : (1:ℝ) < 2) (b:=0)
  rintro p ⟨x,hx,hp⟩
  refine ⟨x,hx,?_⟩
  intro z hz'
  have h := hp z hz'
  simpa only [hz x hx,hz z hz',mul_zero,add_zero] using h

theorem FastDomain.volume_of_height_bound (f : FastDomain μ V D u H)
    (hi : ball (0:E) 1 ⊆ D) {M : ℝ} (hm : H ≤ M) :
    μ D ≤ 2 * (ENNReal.ofReal (M^Module.finrank ℝ E) *
      (μ (closedBall (0:E) (2*(Module.finrank ℝ E:ℝ))) * μ (closedBall (0:E) 2))) := by
  let K := {x ∈ closure D | u x ≤ H}
  have hsub : D ⊆ K := fun x hx => ⟨subset_closure hx,(f.bounds x hx).2⟩
  have h1 : 1 ≤ singularRadialMeasure μ K := by
    have h := measure_mono (μ:=singularRadialMeasure μ) (hi.trans hsub)
    rwa [singularRadialMeasure_ball μ one_pos,ENNReal.ofReal_one] at h
  have h2 := (fast_section_product μ f.opened f.bounded f.convex f.cont f.center
    f.zero f.bounds f.boundary f.even f.mass f.height_pos le_rfl).2
  apply (measure_mono hsub).trans
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ μ K) h1).trans
  apply h2.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ f.height_pos.le hm _)) (by positivity)) (by positivity)

end P21481

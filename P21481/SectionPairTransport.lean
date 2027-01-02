import P21481.SectionPairGeometry
import P21481.SectionChartError
import P21481.SectionFrozenDifferences
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


def FrozenSectionModel (D : Set E) (u : E → ℝ) (k : ℝ) : Prop :=
  IsOpen D ∧ ZeroBoundaryConvex D u ∧ StrictConvexOn ℝ D u ∧
  ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = ENNReal.ofReal k * μ A

def FrozenSectionPair (x : E) (D A : Set E) (u v : E → ℝ) (k h l r m M e : ℝ) : Prop :=
  ∃ L : E ≃ₗ[ℝ] E,
    let T := cutChart L (-L x)
    let d := (Module.finrank ℝ E:ℝ)
    let t := volumeFactor L ^ (2/d)
    let U := fun y => t * u (T.symm y)
    let V := fun y => t * v (T.symm y)
    T x = 0 ∧ ball (0:E) r ⊆ T '' A ∧ T '' A ⊆ T '' D ∧ T '' D ⊆ ball 0 (2*d+1) ∧
    m ≤ t*h ∧ t*h ≤ M ∧ FrozenSectionModel μ (T '' D) U k ∧
    FrozenSectionModel μ (T '' A) V k ∧
    ∀ y ∈ T '' A, |(U y + t*h) - (V y + t*l)| ≤ e

theorem section_pair_transport {v : E → ℝ} {k l m M e : ℝ}
    (hh : 0 < h) (hk : 0 < k) (ho : IsOpen D) (ha : IsOpen A)
    (hu : ZeroBoundaryConvex D u) (hv : ZeroBoundaryConvex A v)
    (hm : ∀ B ⊆ D, MeasurableSet B → μ (slopeImage D u B) = ENNReal.ofReal k * μ B)
    (hn : ∀ B ⊆ A, MeasurableSet B → μ (slopeImage A v B) = ENNReal.ofReal k * μ B)
    (he : ∀ y ∈ A, |(u y + h) - (v y + l)| ≤ e*h)
    (hg : ∃ L : E ≃ₗ[ℝ] E,
      let T := cutChart L (-L x)
      let d := (Module.finrank ℝ E:ℝ)
      let t := volumeFactor L ^ (2/d)
      T x = 0 ∧ ball (0:E) r ⊆ T '' A ∧ T '' A ⊆ T '' D ∧ T '' D ⊆ ball 0 (2*d+1) ∧
      m ≤ t*h ∧ t*h ≤ M) :
    FrozenSectionPair μ x D A u v k h l r m M (|e| * M) := by
  obtain ⟨L,hz,hi,hs,hd,hl,hM⟩ := hg
  have hb := isBounded_ball.subset hd
  refine ⟨L,hz,hi,hs,hd,hl,hM,section_frozen_chart μ L _ hk ho hu hb hm,
    section_frozen_chart μ L _ hk ha hv (hb.subset hs) hn,?_⟩
  have := volumeFactor_pos L
  exact section_chart_error (cutChart L (-L x)) hh.le (by positivity) hM he
end P21481

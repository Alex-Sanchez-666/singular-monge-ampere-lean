import P21481.LimitRadiusCutoff
open Set Metric Filter Topology TopologicalSpace
namespace P21481

def stableRegion {X : Type*} [TopologicalSpace X] (P : ℕ → Set X → Prop) : Set X :=
  {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᶠ i in atTop, ∀ S ⊆ U, P i S}

theorem stableRegion_open {X : Type*} [TopologicalSpace X] (P : ℕ → Set X → Prop) :
    IsOpen (stableRegion P) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,ho,hx,he⟩
  exact mem_of_superset (ho.mem_nhds hx) fun y hy => ⟨U,ho,hy,he⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def emptySlopeRegion (u : ℕ → E → ℝ) (v : ℝ) : Set E :=
  stableRegion fun i S => slopeImage univ (u i) S ∩ sectionAt univ (u i) v = ∅

def fullSlopeRegion (u : ℕ → E → ℝ) (v : ℝ) : Set E :=
  stableRegion fun i S =>
    slopeImage univ (u i) S ∩ sectionAt univ (u i) v = slopeImage univ (u i) S

noncomputable def supportRadius (B : ℝ → NonemptyCompacts E) (v : ℝ) (θ : E) :=
  (ENNReal.ofReal (derivWithin (fun t => bodyGain (B t) θ 0) (Ioi v) v))⁻¹

end P21481

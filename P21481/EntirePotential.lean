import P21481.PolarFunctional
open MeasureTheory Set
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An entire normalized potential with its Alexandrov measure. -/
structure EntirePotential (μ : Measure E) where
  f : E → ℝ
  ν : Measure E
  convex : ConvexOn ℝ univ f
  nonneg : ∀ z, 0 ≤ f z
  zero : f 0 = 0
  mass : ∀ S, MeasurableSet S → ν S = μ (slopeImage univ f S)

variable {μ : Measure E}

noncomputable def EntirePotential.P (u : EntirePotential μ) :=
  polarFunctional μ u.ν u.convex u.nonneg

def EntirePotential.Pinched (u : EntirePotential μ) (ε : ℝ) : Prop :=
  ∀ S, MeasurableSet S →
    ENNReal.ofReal (1-ε) * singularRadialMeasure μ S ≤ u.ν S ∧
    u.ν S ≤ ENNReal.ofReal (1+ε) * singularRadialMeasure μ S

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem EntirePotential.Pinched.mono {u : EntirePotential μ} {ε η : ℝ}
    (h : u.Pinched ε) (he : ε ≤ η) : u.Pinched η := by
  intro S hS
  obtain ⟨hl,hr⟩ := h S hS
  constructor
  · apply le_trans _ hl
    gcongr
  · apply le_trans hr
    gcongr

end P21481

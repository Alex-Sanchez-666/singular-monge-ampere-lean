import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import P21481.ConvexRegions

/-!
The measure identity and conditional-distribution step in Lemma regions.
The generic relation has an almost-everywhere selected value and unique rank.
Null-measurability of its image is explicit, allowing completed measures.
-/
namespace P21481
open Set MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Image of a set through a relation, with no choice of a single-valued map. -/
def relationImage (S : X → Set Y) (A : Set X) : Set Y :=
  {y | ∃ x ∈ A, y ∈ S x}

omit [MeasurableSpace Y] in
/-- A selected value with a unique rank recovers every rank event almost everywhere. -/
theorem relationImage_preimage_ae {ν : Measure X} {Q : X → Y} {S : X → Set Y}
    {A B : Set X} (hAB : A ⊆ B)
    (hrel : ∀ᵐ x ∂ν, x ∈ B ∧ Q x ∈ S x ∧
      ∀ z ∈ B, Q x ∈ S z → z = x) :
    Q ⁻¹' relationImage S A =ᵐ[ν] A := by
  filter_upwards [hrel] with x hx
  apply propext
  constructor
  · rintro ⟨z, hzA, hz⟩
    have hzx := hx.2.2 z (hAB hzA) hz
    simpa [hzx] using hzA
  · intro hxA
    exact ⟨x, hxA, hx.2.1⟩

/-- The inverse mass identity is valid for images measurable in the completion. -/
theorem relationImage_measure {ν : Measure X} {Q : X → Y} {S : X → Set Y}
    {A B : Set X} (hQ : Measurable Q) (hAB : A ⊆ B)
    (hrel : ∀ᵐ x ∂ν, x ∈ B ∧ Q x ∈ S x ∧
      ∀ z ∈ B, Q x ∈ S z → z = x)
    (himage : NullMeasurableSet (relationImage S A) (ν.map Q)) :
    ν.map Q (relationImage S A) = ν A := by
  rw [Measure.map_apply₀ hQ.aemeasurable himage]
  exact measure_congr (relationImage_preimage_ae hAB hrel)

/-- Pushforward commutes with restriction when the restricting target event is
the corresponding relation image. This includes null-measurable target images. -/
theorem relationImage_restrict_map {ν : Measure X} {Q : X → Y} {S : X → Set Y}
    {A B : Set X} (hQ : Measurable Q) (hAB : A ⊆ B)
    (hrel : ∀ᵐ x ∂ν, x ∈ B ∧ Q x ∈ S x ∧
      ∀ z ∈ B, Q x ∈ S z → z = x)
    (himage : NullMeasurableSet (relationImage S A) (ν.map Q)) :
    (ν.map Q).restrict (relationImage S A) = (ν.restrict A).map Q := by
  have hae := relationImage_preimage_ae hAB hrel
  ext T hT
  rw [Measure.restrict_apply hT,
    Measure.map_apply₀ hQ.aemeasurable (hT.nullMeasurableSet.inter himage),
    Measure.map_apply hQ hT, Measure.restrict_apply (hQ hT)]
  apply measure_congr
  filter_upwards [hae] with x hx
  apply propext
  change (Q x ∈ T ∧ Q x ∈ relationImage S A) ↔ (Q x ∈ T ∧ x ∈ A)
  exact and_congr_right (fun _ => Iff.of_eq hx)

/-- Conditioning ranks on A and pushing forward gives the observation law
conditioned on the full relation image. -/
theorem relationImage_cond_map {ν : Measure X} {Q : X → Y} {S : X → Set Y}
    {A B : Set X} (hQ : Measurable Q) (hAB : A ⊆ B)
    (hrel : ∀ᵐ x ∂ν, x ∈ B ∧ Q x ∈ S x ∧
      ∀ z ∈ B, Q x ∈ S z → z = x)
    (himage : NullMeasurableSet (relationImage S A) (ν.map Q)) :
    (ProbabilityTheory.cond ν A).map Q =
      ProbabilityTheory.cond (ν.map Q) (relationImage S A) := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ hQ.aemeasurable.restrict,
    relationImage_measure hQ hAB hrel himage,
    relationImage_restrict_map hQ hAB hrel himage]

/-- Almost-everywhere inverse ranks make all Borel relation images measurable
in the completed target measure. The proof uses Lusin–Souslin on a measurable
conull set where the selected transport is injective. -/
theorem relationImage_nullMeasurable [StandardBorelSpace X]
    [MeasurableSpace.CountablySeparated Y]
    {ν : Measure X} {Q : X → Y} {S : X → Set Y} {A B : Set X}
    (hQ : Measurable Q) (hA : MeasurableSet A) (hAB : A ⊆ B)
    (hrel : ∀ᵐ x ∂ν, x ∈ B ∧ Q x ∈ S x ∧
      ∀ z ∈ B, Q x ∈ S z → z = x) :
    NullMeasurableSet (relationImage S A) (ν.map Q) := by
  let good := {x | x ∈ B ∧ Q x ∈ S x ∧ ∀ z ∈ B, Q x ∈ S z → z = x}
  have hbad : ν goodᶜ = 0 := ae_iff.mp hrel
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbad
  let G := Nᶜ
  have hGmeas : MeasurableSet G := hNmeas.compl
  have hGgood : G ⊆ good := by
    intro x hx
    by_contra h
    exact hx (hNsub h)
  have hGae : ∀ᵐ x ∂ν, x ∈ G := by
    rw [ae_iff]
    simpa [G] using hNzero
  have hinj : InjOn Q G := by
    intro x hx z hz hq
    have hgz := hGgood hz
    have hsz : Q x ∈ S z := hq ▸ hgz.2.1
    exact ((hGgood hx).2.2 z hgz.1 hsz).symm
  have hQG : MeasurableSet (Q '' G) :=
    hGmeas.image_of_measurable_injOn hQ hinj
  have hQA : MeasurableSet (Q '' (A ∩ G)) :=
    (hA.inter hGmeas).image_of_measurable_injOn hQ (hinj.mono inter_subset_right)
  have hfull : ∀ᵐ y ∂ν.map Q, y ∈ Q '' G := by
    apply (ae_map_iff hQ.aemeasurable hQG).2
    filter_upwards [hGae] with x hx
    exact ⟨x, hx, rfl⟩
  apply hQA.nullMeasurableSet.congr
  filter_upwards [hfull] with y hy
  apply propext
  constructor
  · rintro ⟨x, ⟨hxA, hxG⟩, rfl⟩
    exact ⟨x, hxA, (hGgood hxG).2.1⟩
  · rintro ⟨z, hzA, hz⟩
    rcases hy with ⟨x, hxG, rfl⟩
    have hzx := (hGgood hxG).2.2 z (hAB hzA) hz
    exact ⟨x, ⟨hzx ▸ hzA, hxG⟩, rfl⟩

/-- The full inverse identity, restriction identity and conditional identity
for every Borel rank event, with completed target measure. -/
theorem relationImage_inverse_and_cond [StandardBorelSpace X]
    [MeasurableSpace.CountablySeparated Y]
    {ν : Measure X} {Q : X → Y} {S : X → Set Y} {A B : Set X}
    (hQ : Measurable Q) (hA : MeasurableSet A) (hAB : A ⊆ B)
    (hrel : ∀ᵐ x ∂ν, x ∈ B ∧ Q x ∈ S x ∧
      ∀ z ∈ B, Q x ∈ S z → z = x) :
    ν.map Q (relationImage S A) = ν A ∧
    (ν.map Q).restrict (relationImage S A) = (ν.restrict A).map Q ∧
    (ProbabilityTheory.cond ν A).map Q =
      ProbabilityTheory.cond (ν.map Q) (relationImage S A) := by
  have hm := relationImage_nullMeasurable hQ hA hAB hrel
  exact ⟨relationImage_measure hQ hAB hrel hm,
    relationImage_restrict_map hQ hAB hrel hm,
    relationImage_cond_map hQ hAB hrel hm⟩

section Slopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem relationImage_slopes_closedBall (D : Set E) (u : E → ℝ) (a : ℝ) :
    relationImage (slopes D u) (Metric.closedBall (0 : E) a) =
      slopeRegion (slopes D u) a := by
  ext y
  simp only [relationImage, slopeRegion, mem_ofPred_eq, Metric.mem_closedBall,
    dist_zero_right]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The paper's C_a version. The transport and inverse-rank assumptions are
explicit, and measurability of C_a is derived by the generic theorem. -/
theorem slopeRegion_inverse_and_cond {ν : Measure E} {Q : E → E} {u : E → ℝ}
    {a : ℝ} (hQ : Measurable Q) (ha : a < 1)
    (hrel : ∀ᵐ x ∂ν, x ∈ Metric.ball (0 : E) 1 ∧
      Q x ∈ slopes (Metric.ball (0 : E) 1) u x ∧
      ∀ z ∈ Metric.ball (0 : E) 1,
        Q x ∈ slopes (Metric.ball (0 : E) 1) u z → z = x) :
    ν.map Q (slopeRegion (slopes (Metric.ball (0 : E) 1) u) a) =
      ν (Metric.closedBall (0 : E) a) ∧
    (ν.map Q).restrict (slopeRegion (slopes (Metric.ball (0 : E) 1) u) a) =
      (ν.restrict (Metric.closedBall (0 : E) a)).map Q ∧
    (ProbabilityTheory.cond ν (Metric.closedBall (0 : E) a)).map Q =
      ProbabilityTheory.cond (ν.map Q)
        (slopeRegion (slopes (Metric.ball (0 : E) 1) u) a) := by
  simpa only [relationImage_slopes_closedBall] using
    relationImage_inverse_and_cond hQ measurableSet_closedBall
      (Metric.closedBall_subset_ball ha) hrel

end Slopes

end P21481

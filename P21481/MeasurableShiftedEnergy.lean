import P21481.ShiftedInverse
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem continuous_shifted_energy {X : Type*} [TopologicalSpace X]
    {C J : X → E →ₗ[ℝ] E} {w : X → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ x v, 0 ≤ ⟪C x v,v⟫)
    (hc : ∀ v, Continuous (fun x => C x v)) (hj : ∀ v, Continuous (fun x => J x v))
    (hw : Continuous w) :
    Continuous (fun x => jacobianEnergy (w x) (J x) (shiftedInverse (C x) δ)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact jacobianEnergy_limit hd (shiftedInverse_apply hd (hp x))
    (D := C) (T := fun y => shiftedInverse (C y) δ) (A := J) hp
    (fun y => shiftedInverse_apply hd (hp y))
    (fun v => (hc v).tendsto x) (fun v => (hj v).tendsto x) (hw.tendsto x)

theorem measurable_shifted_energy {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    {C : X → E →ₗ[ℝ] E} {J : X → E →L[ℝ] E} {w : X → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ x v, 0 ≤ ⟪C x v,v⟫) (hc : ∀ v, Continuous (fun x => C x v))
    (hj : Measurable J) (hw : Continuous w) :
    Measurable (fun x => jacobianEnergy (w x) (J x).toLinearMap (shiftedInverse (C x) δ)) := by
  have h := continuous_shifted_energy (X := X × (E →L[ℝ] E))
    (C := fun p => C p.1) (J := fun p => p.2.toLinearMap) (w := fun p => w p.1)
    hd (fun p => hp p.1) (fun v => (hc v).comp continuous_fst)
    (fun v => continuous_snd.clm_apply continuous_const) (hw.comp continuous_fst)
  exact h.measurable.comp (measurable_id.prodMk hj)

end P21481

import P21481.CutoffProductAE
import P21481.AngularLossUpper
import P21481.AngularUnitAE
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem angular_loss_integral {X : Type*} [MeasurableSpace X] (α : Measure X)
    {r z : X → ℝ} (hr : Measurable r) (hz : Measurable z)
    {β : ℝ} (hb : 0 < β) (hp : ∀ᵐ x ∂α, 0 < r x ∧ β ≤ z x)
    (hi : Integrable r α) (hw : Integrable (fun x => r x * z x) α) :
    Integrable (fun x => angularLoss (r x) (z x)) α ∧
    0 ≤ (∫ x, angularLoss (r x) (z x) ∂α) ∧
    ((∫ x, angularLoss (r x) (z x) ∂α) = 0 ↔ ∀ᵐ x ∂α, z x = 1) := by
  have hn : ∀ᵐ x ∂α, 0 ≤ angularLoss (r x) (z x) := by
    filter_upwards [hp] with x hx
    exact angular_loss_nonneg hx.1.le (hb.trans_le hx.2)
  have hm : Measurable (fun x => angularLoss (r x) (z x)) := by
    unfold angularLoss
    fun_prop
  have H : Integrable (fun x => angularLoss (r x) (z x)) α := by
    refine (hw.add (hi.mul_const (β^2)⁻¹)).mono_nonneg hm.aestronglyMeasurable hn ?_
    filter_upwards [hp] with x hx
    exact angular_loss_upper hx.1.le hb hx.2
  refine ⟨H,integral_nonneg_of_ae hn,?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae hn H]
  constructor
  · intro he
    filter_upwards [he,hp] with x hx h'
    exact (angular_loss_zero h'.1 (hb.trans_le h'.2)).mp hx
  intro he
  filter_upwards [he,hp] with x hx h'
  exact (angular_loss_zero h'.1 (hb.trans_le h'.2)).mpr hx

end P21481

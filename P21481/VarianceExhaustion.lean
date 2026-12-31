import P21481.VaryingCenterFatou
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem variance_exhaustion {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {Z : X → E} {W : X → ℝ} {R : ℝ} (hr : 0 ≤ R) (hw : ∀ y, 0 ≤ W y)
    (hb : ∀ᵐ y ∂ν, ‖Z y‖ ≤ R)
    (hm : ∀ a : E, AEMeasurable (fun y => ENNReal.ofReal (W y) *
      ENNReal.ofReal (‖Z y - a‖^2)) ν)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n))
    (hu : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, y ∈ s n)
    {A : ℝ≥0∞} (hl : ∀ᶠ n in atTop, ∃ a : E,
      (∫⁻ y in s n, ENNReal.ofReal (W y) * ENNReal.ofReal (‖Z y - a‖^2) ∂ν) ≤ A) :
    ∃ a : E, (∫⁻ y, ENNReal.ofReal (W y) * ENNReal.ofReal (‖Z y - a‖^2) ∂ν) ≤ A := by
  let F := fun a y => ENNReal.ofReal (W y) * ENNReal.ofReal (‖Z y - a‖^2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  choose a ha using (fun n : ℕ => hN (n+N) (Nat.le_add_left _ _))
  obtain ⟨p,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0:E) (2*R)).tendsto_subseq
    (fun n => clipCenter_mem hr (a n))
  have hc (y : X) : Continuous (fun z => F z y) := by
    simp only [F,← ENNReal.ofReal_mul (hw y)]
    exact ENNReal.continuous_ofReal.comp (show Continuous (fun z => W y * ‖Z y - z‖^2) by fun_prop)
  have ht : Tendsto (fun n => φ n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N) hφ.tendsto_atTop
  refine ⟨p,varying_center_fatou ν (F := F) hm (Eventually.of_forall hc)
    (s := fun n => s (φ n + N)) (fun n => hs _) (hu.mono fun y hy => ht.eventually hy)
    hlim ?_⟩
  intro n
  refine le_trans ?_ (ha (φ n))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hb] with y hy
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (clipCenter_le hy (a (φ n)))) bot_le

end P21481

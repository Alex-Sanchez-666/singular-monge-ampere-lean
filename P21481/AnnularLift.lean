import P21481.AnnulusBump
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)
open scoped Classical

noncomputable def angDir (p : sphere (0:E) 1) (x : E) : sphere (0:E) 1 :=
  if h : x = 0 then p else
    ⟨‖x‖⁻¹ • x,by rw [mem_sphere,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

omit [FiniteDimensional ℝ E] in
theorem ang_dir_coe (p : sphere (0:E) 1) {x : E} (h : x ≠ 0) :
    (angDir p x : E) = ‖x‖⁻¹ • x := by simp [angDir,h]

omit [FiniteDimensional ℝ E] in
theorem ang_dir_continuous (p : sphere (0:E) 1) {x : E} (h : x ≠ 0) :
    ContinuousAt (angDir p) x := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hc : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  apply hc.congr
  filter_upwards [isOpen_compl_singleton.mem_nhds
    (show x ∈ ({0}ᶜ : Set E) from h)] with y hy
  exact (ang_dir_coe p hy).symm

noncomputable def annularLift (p : sphere (0:E) 1) (F : X) (x : E) : ℝ :=
  (ringBump ‖x‖ / ‖x‖)^2 * F (angDir p x)

omit [FiniteDimensional ℝ E] in
theorem annular_continuous (p : sphere (0:E) 1) (F : X) :
    Continuous (annularLift p F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [ring_bump_near_zero (E:=E)] with y hy
    simp [annularLift,hy]
  exact (((ringBump.continuous.continuousAt.comp continuousAt_id.norm).div
    continuousAt_id.norm (norm_ne_zero_iff.mpr hx)).pow 2).mul
    (F.continuous.continuousAt.comp (ang_dir_continuous p hx))

theorem annular_support (p : sphere (0:E) 1) (F : X) :
    HasCompactSupport (annularLift p F) :=
  ring_supported fun x h => by simp [annularLift,h]
end P21481

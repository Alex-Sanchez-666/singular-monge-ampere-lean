import P21481.Slab
import P21481.Annulus
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

noncomputable def slabConstant (μ : Measure E) :=
  ((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹ *
    (5 ^ Module.finrank ℝ E * μ.real (ball (0:E) 1))

/-- Each dyadic annulus costs at most a constant times the width.
The innermost ball is controlled by its exact radial mass. -/
theorem slab_dyadic (μ : Measure E) [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) {S : Set E} (hm : MeasurableSet S)
    (hs : ∀ x ∈ S, ‖x‖ ≤ 2^n*t ∧ |⟪e,x⟫| ≤ a*t) :
    (singularRadialMeasure μ).real S ≤ t + n * (slabConstant μ * (a*t)) := by
  let ν := singularRadialMeasure μ
  induction n generalizing S with
  | zero =>
    have h : S ⊆ closedBall 0 t := fun x hx => by simpa using (hs x hx).1
    have hf := singularRadialMeasure_closedBall μ ht
    have hle := measureReal_mono (μ := ν) h (by rw [show ν = _ from rfl, hf]; finiteness)
    simpa [ν, measureReal_def, hf, ENNReal.toReal_ofReal ht.le] using hle
  | succ n ih =>
    let r := (2:ℝ)^n*t
    have hr : 0 < r := by unfold r; positivity
    let A := S ∩ closedBall 0 r
    let B := S \ closedBall 0 r
    have hA := ih (S:=A) (hm.inter measurableSet_closedBall)
      (fun x hx => ⟨by simpa [r] using hx.2,(hs x hx.1).2⟩)
    have hb (x) (hx : x ∈ S) : ‖x‖ ≤ 2*r := by
      simpa [r,pow_succ',mul_assoc] using (hs x hx).1
    have hB : ν.real B ≤ slabConstant μ * (a*t) := by
      refine annulus_mass μ hr (mul_pos ha ht) (by positivity)
        (hm.diff measurableSet_closedBall) ?_ (slab_haar μ he hr (mul_pos ha ht) ?_)
      · intro x hx
        exact ⟨le_of_not_ge (by simpa using hx.2),hb x hx.1⟩
      · intro x hx
        exact ⟨hb x hx.1,(hs x hx.1).2⟩
    have heq : S = A ∪ B := by unfold A B; exact (inter_union_sdiff S _).symm
    rw [heq, Nat.cast_succ]
    refine (measureReal_union_le A B).trans ((add_le_add hA hB).trans ?_)
    exact le_of_eq (by ring)

theorem slab_radial (μ : Measure E) [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      (singularRadialMeasure μ).real {x | ‖x‖ < 1 ∧ |⟪e,x⟫| ≤ a*t} ≤
        C*t*Real.log (Real.exp 1/t) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ slabConstant μ := by unfold slabConstant; positivity
  refine ⟨1 + (1+1/Real.log 2) * (slabConstant μ * a), by positivity, ?_⟩
  intro t ht
  have hp := ht.1
  let q := -Real.log t / Real.log 2
  have hl := Real.log_nonpos hp.le ht.2
  have hq : 0 ≤ q := div_nonneg (by linarith) h2.le
  let n := ⌈q⌉₊
  have h1 : 1 ≤ (2:ℝ)^n*t := by
    rw [← Real.log_le_log_iff zero_lt_one (by positivity), Real.log_one,
      Real.log_mul (by positivity) hp.ne', Real.log_pow]
    linarith [(div_le_iff₀ h2).mp (show -Real.log t/Real.log 2 ≤ (n:ℝ) from Nat.le_ceil q)]
  have hn : (n:ℝ) ≤ (1+1/Real.log 2)*(1-Real.log t) := by
    refine (Nat.ceil_lt_add_one hq).le.trans ?_
    unfold q
    rw [div_eq_mul_inv, one_div]
    nlinarith [inv_pos.mpr h2]
  refine (slab_dyadic μ he ha hp n ?_ ?_).trans ?_
  · exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (show Continuous (fun x : E => ⟪e,x⟫) from continuous_const.inner continuous_id).abs continuous_const).measurableSet
  · exact fun _ hx => ⟨hx.1.le.trans h1,hx.2⟩
  · rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ slabConstant μ * (a*t) by positivity),
      mul_nonpos_of_nonneg_of_nonpos hp.le hl]
end P21481

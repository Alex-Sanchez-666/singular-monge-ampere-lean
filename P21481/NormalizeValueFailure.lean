import P21481.EntireDilation
import P21481.TangentModel
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem normalize_value_failure (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) {ε η b : ℝ} (hb : 0 ≤ b)
    {u : EntirePotential μ} (hu : u.Pinched ε) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    (∀ z : E, z ≠ 0 → |u.f z - W z| / ‖z‖^κ < η) →
    ∀ x : E, x ≠ 0 → b < |u.f x - W x| / ‖x‖^κ →
    ∃ A ∈ Ioc b η, ∃ v : EntirePotential μ, v.Pinched ε ∧
      (∀ z : E, |v.f z - W z| ≤ A * ‖z‖^κ) ∧
      ∃ y : E, ‖y‖ = 1 ∧ A/2 < |v.f y - W y| := by
  intro d κ W h x hx hx'
  have hd' : 0 < d := by unfold d; omega
  let S := (fun z => |u.f z - W z| / ‖z‖^κ) '' {z : E | z ≠ 0}
  have ht : η ∈ upperBounds S := by
    rintro _ ⟨z,hz,rfl⟩
    exact (h z hz).le
  let A := sSup S
  have hA : b < A := hx'.trans_le (le_csSup ⟨η,ht⟩ ⟨x,hx,rfl⟩)
  have hp := hb.trans_lt hA
  have hn : S.Nonempty := ⟨_,x,hx,rfl⟩
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := exists_lt_of_lt_csSup hn (show A/2 < A by linarith)
  change w ≠ 0 at hw
  let r := ‖w‖^((d:ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have heq : r^d = ‖w‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hd'.ne'
  let y := ‖w‖⁻¹ • w
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hwy : (r^d) • y = w := by rw [heq]; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w
  obtain ⟨v,hv,hvs⟩ := entire_dilation μ hu hr
  have he (z : E) :
      |v.f z - W z| / ‖z‖^κ = |u.f ((r^d) • z) - W ((r^d) • z)| / ‖(r^d) • z‖^κ := by
    have hW : W z = W ((r^d) • z) / (r^d*r) :=
      congrFun (tangent_model hd' hr (μ.real (ball (0:E) 1))).symm z
    rw [hvs,hW]
    change |u.f ((r^d) • z) / (r^d*r) - _| / _ = _
    unfold κ
    rw [← sub_div,abs_div,abs_of_pos (mul_pos (pow_pos hr d) hr),critical_scale hd' hr]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨A,⟨hA,csSup_le hn (fun _ hz => ht hz)⟩,v,hv,?_,y,hy,?_⟩
  · intro z
    by_cases hz : z = 0
    · have hk : 0 < κ := by unfold κ; positivity
      simp [hz,v.zero,W,modelRadial,Real.zero_rpow hk.ne',κ]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) κ)).mp
    rw [he]
    exact le_csSup ⟨η,ht⟩ ⟨_,smul_ne_zero (pow_ne_zero d hr.ne') hz,rfl⟩
  · have ht' := he y
    rw [hy,Real.one_rpow,div_one,hwy] at ht'
    rwa [ht']

end P21481

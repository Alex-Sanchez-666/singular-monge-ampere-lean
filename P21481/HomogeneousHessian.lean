import P21481.CurveJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

theorem homogeneous_hessian {f : E → ℝ} (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hh : ∀ z, ∀ r : ℝ, 0 < r → f (r • z) = r^2*f z)
    (hx : x ≠ 0) (v : E) {r : ℝ} (hr : 0 < r) :
    lineSecond f (r • x) v = lineSecond f x v := by
  have h1 := curve_line_jet (hs x hx) v
  have h2 := curve_line_jet (hs _ (smul_ne_zero hr.ne' hx)) (r • v)
  have h3 : CurveJet (fun t : ℝ => r^2*f (x+t • v))
      (fun t : ℝ => r^2*lineFirst f (x+t • v) v) (r^2*lineSecond f x v) :=
    ⟨h1.1.mono (fun _ h => h.const_mul _),h1.2.const_mul _⟩
  have he := (curveJet_unique h2 h3 (Eventually.of_forall fun t => by
    dsimp only
    rw [← hh _ _ hr,smul_add,smul_comm r t])).2
  simp only [map_smul,smul_apply,smul_eq_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  unfold lineSecond at *
  linarith only [he]

theorem hessian_normalized {f : E → ℝ} (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hh : ∀ z, ∀ r : ℝ, 0 < r → f (r • z) = r^2*f z)
    (hx : x ≠ 0) (hv : v ≠ 0) :
    lineSecond f x v =
      lineSecond f (‖x‖⁻¹ • x) (‖v‖⁻¹ • v) * ‖v‖^2 := by
  rw [homogeneous_hessian hs hh hx _ (inv_pos.mpr (norm_pos_iff.mpr hx))]
  unfold lineSecond
  simp only [map_smul,smul_apply,smul_eq_mul]
  have h := norm_ne_zero_iff.mpr hv
  field_simp
end P21481

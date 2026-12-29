import P21481.QuotientChord
import P21481.LiftedHeight
import P21481.RayPotential
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

omit [FiniteDimensional ℝ E] in
theorem strict_sq_chord (hne : x ≠ y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s+t = 1) : ‖s • x + t • y‖^2 < s*‖x‖^2 + t*‖y‖^2 := by
  have h : ‖s • x+t • y‖^2 =
      s*‖x‖^2+t*‖y‖^2 - s*t*‖x-y‖^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
      real_inner_smul_left,real_inner_smul_right,Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg ht.le]
    obtain rfl := eq_sub_of_add_eq hst
    ring
  rw [h]
  exact sub_lt_self _ (mul_pos (mul_pos hs ht)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))))

theorem lifted_quotient_strict {m n : ℕ} (hm : n < m)
    (e : E) (hf : ConcaveOn ℝ W f) (hp : ∀ w ∈ W, 0 < f w) :
    StrictConvexOn ℝ (sectionCone e W)
      (fun y => (‖y‖^2)^m / (liftedHeight e f y)^n) := by
  have hc := liftedHeight_concave e hf
  have hpos : ∀ z ∈ sectionCone e W, 0 < liftedHeight e f z :=
    fun _ hz => mul_pos hz.1 (hp _ hz.2)
  have hsq : ∀ z ∈ sectionCone e W, 0 < ‖z‖^2 :=
    fun _ hz => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (ray_ne_zero hz.1))
  refine ⟨hc.1,?_⟩
  intro u hu v hv hne s t hs ht hst
  have hz := hc.1 hu hv hs.le ht.le hst
  exact strict_quotient_chord hm (hsq _ hz) (hpos _ hz)
    (hsq _ hu) (hpos _ hu) (hsq _ hv) (hpos _ hv) hs ht hst
    (strict_sq_chord hne hs ht hst) (hc.2 hu hv hs.le ht.le hst)
end P21481

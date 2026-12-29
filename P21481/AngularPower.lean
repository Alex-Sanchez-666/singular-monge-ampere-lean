import P21481.LiftedQuotient
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

noncomputable def inverseRoot {B : Type*} (n : ℕ) (g : B → ℝ) (w : B) : ℝ :=
  g w ^ (-(n:ℝ)⁻¹)

omit [FiniteDimensional ℝ E] in
theorem inverseRoot_pow (ha : 0 < a) {w : V} (hw : 0 < f w) :
    inverseRoot a f w ^ a = (f w)⁻¹ := by
  rw [inverseRoot,Real.rpow_neg hw.le,inv_pow,Real.rpow_inv_natCast_pow hw.le ha.ne']

theorem angular_power_strict (e : E) {m r : ℕ} (ha : 0 < a) (hm : r*a < m)
    (hp : ∀ w ∈ W, 0 < f w) (hc : ConcaveOn ℝ W (inverseRoot a f)) :
    StrictConvexOn ℝ (sectionCone e W)
      (fun y => rayMono e m (r*a) y * (f (sectionAngle V e y))^r) := by
  have h := lifted_quotient_strict hm e hc (fun w hw => Real.rpow_pos_of_pos (hp w hw) _)
  apply h.congr
  intro z hz
  have hpow := inverseRoot_pow ha (hp _ hz.2)
  simp only [liftedHeight,rayMono,mul_pow,div_eq_mul_inv,mul_inv,inv_pow]
  rw [mul_comm r a,pow_mul (inverseRoot a f _),hpow]
  simp [mul_assoc]
end P21481

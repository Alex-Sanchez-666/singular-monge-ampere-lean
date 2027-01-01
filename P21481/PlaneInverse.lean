import P21481.PlaneCoordinates
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_inverse_differentiable (h : PlaneCoordinates U X Y T) {p y a b : ℝ}
    (ha : 0 < a) (hx : HasFDerivAt X (planeCovector a b) (T p y,y)) :
    DifferentiableAt ℝ (Function.uncurry T) (p,y) := by
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  let R := (planeCovector a⁻¹ (-a⁻¹*b)).prod S
  let g := fun z : ℝ × ℝ => (T z.1 z.2,z.2)
  let f := fun z : ℝ × ℝ => (X z,z.2)
  have hg : Continuous g := h.continuous.prodMk continuous_snd
  have hf : HasFDerivAt f ((planeCovector a b).prod S) (g (p,y)) :=
    hx.prodMk (hasFDerivAt_snd)
  have hi : Function.LeftInverse R ((planeCovector a b).prod S) := by
    rintro ⟨u,v⟩
    change (a⁻¹*(a*u+b*v)+(-a⁻¹*b)*v,v) = (u,v)
    congr 1
    field_simp
    ring
  have he : (f ∘ g) =ᶠ[𝓝 (p,y)] id := by
    refine Eventually.of_forall ?_
    rintro ⟨u,v⟩
    exact Prod.ext (h.inverse u v) rfl
  have hd := HasFDerivAt.of_comp_of_leftInverse hg.continuousAt hf (hasFDerivAt_id _) he hi
  exact hd.fst.differentiableAt

theorem plane_inverse_derivatives (h : PlaneCoordinates U X Y T) {p y a b : ℝ}
    (ha : 0 < a) (hx : HasFDerivAt X (planeCovector a b) (T p y,y)) :
    HasDerivAt (fun q => T q y) (1/a) p ∧ HasDerivAt (T p) (-b/a) y := by
  have ht := plane_inverse_differentiable h ha hx
  have hp : DifferentiableAt ℝ (fun q => T q y) p :=
    DifferentiableAt.comp (f:=fun t : ℝ => (t,y)) p ht (by fun_prop)
  have hy : DifferentiableAt ℝ (T p) y :=
    DifferentiableAt.comp (f:=fun t : ℝ => (p,t)) y ht (by fun_prop)
  have h1 := hx.comp_hasDerivAt p (hp.hasDerivAt.prodMk (hasDerivAt_const p y))
  have h2 := hx.comp_hasDerivAt (f:=fun t => (T p t,t)) y (hy.hasDerivAt.prodMk (hasDerivAt_id' y))
  simp only [Function.comp_def,h.inverse,planeCovector_apply,mul_zero,add_zero,mul_one] at h1 h2
  constructor
  · apply hp.hasDerivAt.congr_deriv
    have he := h1.unique (hasDerivAt_id' p)
    rw [eq_div_iff ha.ne',mul_comm]
    exact he
  apply hy.hasDerivAt.congr_deriv
  have he := h2.unique (hasDerivAt_const y p)
  rw [eq_div_iff ha.ne',mul_comm]
  linarith only [he]

end
end P21481

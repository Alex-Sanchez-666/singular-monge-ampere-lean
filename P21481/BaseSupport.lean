import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a nonempty compact base, evaluated in its own space. -/
noncomputable def baseSupport (J : Set E) (z : E) : ℝ :=
  sSup ((fun p => ⟪p,z⟫) '' J)

theorem le_baseSupport {J : Set E} (hk : IsCompact J) {p : E} (hp : p ∈ J) (z : E) :
    ⟪p,z⟫ ≤ baseSupport J z :=
  le_csSup (hk.image (continuous_id.inner continuous_const)).bddAbove (mem_image_of_mem _ hp)

theorem baseSupport_continuous {J : Set E} (hk : IsCompact J) (hn : J.Nonempty) :
    Continuous (baseSupport J) := by
  obtain ⟨R,hR,hb⟩ := hk.isBounded.exists_pos_norm_le
  have hl (x y : E) : baseSupport J x ≤ baseSupport J y + R*‖x-y‖ := by
    apply csSup_le (hn.image _)
    rintro _ ⟨p,hp,rfl⟩
    have h := (real_inner_le_norm p (x-y)).trans
      (mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg _))
    rw [inner_sub_right] at h
    linarith [le_baseSupport hk hp y]
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε/R,by positivity,?_⟩
  intro y hy
  rw [dist_eq_norm,lt_div_iff₀ hR] at hy
  have h := hl x y
  rw [norm_sub_rev] at h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hl y x]

end P21481

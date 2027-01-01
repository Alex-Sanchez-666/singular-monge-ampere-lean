import P21481.PlaneEnvelope
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_legendre_vertical_continuous (h : PlaneCoordinates U X Y T) :
    Continuous (fun z : ℝ × ℝ => deriv (planeLegendre U T z.1) z.2) := by
  simp_rw [fun p y => (plane_legendre_dy h p y).deriv]
  exact (h.vertical.comp (h.continuous.prodMk continuous_snd)).neg

theorem plane_legendre_measurable (h : PlaneCoordinates U X Y T) (y : ℝ) :
    StronglyMeasurable (fun p => planeLegendre U T p y) ∧
      StronglyMeasurable (fun p => deriv (planeLegendre U T p) y) := by
  have hh : Continuous (fun p => planeLegendre U T p y) :=
    continuous_iff_continuousAt.mpr fun p => (plane_legendre_dp h p y).continuousAt
  have hd : Continuous (fun p => deriv (planeLegendre U T p) y) :=
    (plane_legendre_vertical_continuous h).comp (continuous_id'.prodMk continuous_const)
  exact ⟨hh.stronglyMeasurable,hd.stronglyMeasurable⟩

theorem plane_legendre_vertical_growth (h : PlaneCoordinates U X Y T) {c C : ℝ}
    (hv : ∀ p y, |Y (T p y,y)| ≤ C*Real.sqrt (1+|p|+Real.sqrt (4*c*|y|))) :
    PlaneHeightGrowth c C (planeLegendre U T) := by
  intro p y
  rw [(plane_legendre_dy h p y).deriv,abs_neg]
  exact hv p y

end
end P21481

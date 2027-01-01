import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem short_increment (F : Submodule ℝ E) {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) (x : E) (z : F) {t : ℝ} (ht : 0 < t) :
    ∃ p ∈ dualEffective f, f (x + t • (z:E)) ≤ f x + t * ⟪F.orthogonalProjectionOnto p,z⟫ := by
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ hc (mem_univ (x + t • (z:E)))
  refine ⟨p,⟨max (‖x + t • (z:E)‖*‖p‖) t,ht.trans_le (le_max_right _ _),
    sectionAt_mono (le_max_left _ _) (slope_mem_section hp (hn _))⟩,?_⟩
  have h := hp x (mem_univ _)
  rw [show x - (x + t • (z:E)) = -(t • (z:E)) by abel,inner_neg_right,
    real_inner_smul_right] at h
  rw [F.inner_orthogonalProjectionOnto_eq_of_mem_right]
  linarith

end P21481

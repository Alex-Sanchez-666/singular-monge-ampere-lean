import P21481.AxialCrossingLimit
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem nonradial_of_axial_crossings {f : ℕ → E → ℝ} {u : E → ℝ}
    (hc : ConvexOn ℝ univ u) (hz : u 0 = 0) (hu : TendstoLocallyUniformly f u atTop)
    {r : ℕ → ℝ} {B : ℝ} (hr : ∀ i, r i ∈ Icc 0 B)
    {e g : E} (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (hx : ∀ i, f i (r i • e) = 1) (hy : ∀ i, f i ((2*r i) • g) = 1) :
    (∃ a > (0:ℝ), u (a • e) = 1 ∧ u ((2*a) • g) = 1) ∧
    (∀ (d : ℕ) (ω : ℝ), u ≠ modelRadial d ω) := by
  obtain ⟨a,ha,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hr
  have hcont := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hl : TendstoLocallyUniformly (f ∘ φ) u atTop := by
    rw [Metric.tendstoLocallyUniformly_iff] at hu ⊢
    intro ε hε x
    obtain ⟨s,hs,hh⟩ := hu ε hε x
    exact ⟨s,hs,hφ.tendsto_atTop.eventually hh⟩
  have h1 := axial_crossing_limit hcont hl ht (x:=e) (fun i => hx (φ i))
  have h2 := axial_crossing_limit hcont hl (ht.const_mul 2) (x:=g) (fun i => hy (φ i))
  have hp : 0 < a := by
    rcases ha.1.eq_or_lt with h|h
    · rw [← h,zero_smul,hz] at h1
      norm_num at h1
    exact h
  refine ⟨⟨a,hp,h1,h2⟩,?_⟩
  rw [mul_smul] at h2
  exact (axial_ratio_nonradial hc hz (x:=a • e) (z:=a • g)
    (by simp only [norm_smul,he,hg]) h1 h2).2

end P21481

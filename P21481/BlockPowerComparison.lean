import P21481.EvenLinearLower
import P21481.ShortLipschitz
import P21481.LongPowerComparison
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem block_power_comparison (V : Submodule ℝ E)
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c) {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (he : ∀ x, f (-x) = f x)
    (hi : (interior (sectionAt univ f 1)).Nonempty)
    (hj : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)))
    (hl : TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x)/R^p)
      (fun x => c * ‖V.orthogonalProjectionOnto x‖^p) atTop) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ (x : V) (z : Vᗮ),
      a*(1+‖x‖^p+‖z‖) ≤ 1+f ((x:E)+(z:E)) ∧
      1+f ((x:E)+(z:E)) ≤ b*(1+‖x‖^p+‖z‖) := by
  obtain ⟨C,hC,hlin⟩ := even_linear_lower hn he hi
  obtain ⟨B,hB,hinc⟩ := short_lipschitz Vᗮ hf hn hj
  obtain ⟨A,hA,M,hM,hpow⟩ := long_power_comparison V hp hc
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hn hl
  let L := 1+A*(1+B*C)+C
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L⁻¹,inv_pos.mpr hL,1+M+B,by positivity,?_⟩
  intro x z
  have hz : ‖z‖ ≤ C*(1+f ((x:E)+(z:E))) := by
    have h := Vᗮ.norm_orthogonalProjectionOnto_apply_le ((x:E)+(z:E))
    have hx : (x:E) ∈ Vᗮᗮ := by simp
    rw [map_add,Vᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal hx,zero_add,
      Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self] at h
    exact h.trans (hlin _)
  obtain ⟨h1,h2⟩ := hpow x x.property
  change ‖x‖^p ≤ A*(1+f x) at h1
  change f x ≤ M*(1+‖x‖^p) at h2
  obtain ⟨h3,h4⟩ := abs_le.mp (hinc x z)
  constructor
  · rw [inv_mul_le_iff₀ hL]
    have ha : 1+f x ≤ (1+B*C)*(1+f ((x:E)+(z:E))) := by
      linarith [mul_le_mul_of_nonneg_left hz hB.le]
    unfold L
    linarith [hn ((x:E)+(z:E)),mul_le_mul_of_nonneg_left ha hA.le]
  have hnn := Real.rpow_nonneg (norm_nonneg x) p
  linarith [norm_nonneg z,mul_nonneg hM.le (norm_nonneg z),mul_nonneg hB.le hnn]

end P21481

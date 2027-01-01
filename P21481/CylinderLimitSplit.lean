import P21481.CylinderLimitConvex
import P21481.CarrierSuperadditive
import P21481.FiniteConjugatePower
import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cylinder_limit_split (V : Submodule ℝ E) (k : ℕ) (hkp : 0 < k)
    {f H : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) (h0 : f 0 = 0)
    (hk : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (h : ∀ (x : V) (z : Vᗮ), Tendsto (fun n => cylinderScale V f k (t n) x z)
      atTop (𝓝 (H ((x:E)+(z:E)))))
    {c : ℝ} (hc' : 0 < c) (hl : ∀ x ∈ V, H x = c * ‖x‖ ^ (1+1/(k:ℝ)))
    (hp : 0 < μ (slopeImage univ H univ))
    (hz : μ (slopeImage univ H (V : Set E)ᶜ) = 0) :
    ∀ (x : V) (z : Vᗮ), H ((x:E)+(z:E)) =
      c * ‖x‖ ^ (1+1/(k:ℝ)) + baseSupport (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)) z := by
  let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)
  obtain ⟨hshort,hbound⟩ := cylinder_restriction V k hc hn h0 hk ht
    (fun x z => H ((x:E)+(z:E))) h
  have hval (z : Vᗮ) : H z = baseSupport J z := by simpa [J] using hshort z
  have hj : J.Nonempty := by
    have hmem : (0:E) ∈ dualEffective f := by
      refine ⟨1,one_pos,?_⟩
      intro w _
      rw [inner_zero_left]
      linarith [hn w]
    exact ⟨_,subset_closure (mem_image_of_mem _ hmem)⟩
  have hzero : H 0 = 0 := by
    rw [hl _ V.zero_mem,norm_zero,Real.zero_rpow (by positivity : (1:ℝ)+1/(k:ℝ) ≠ 0),mul_zero]
  have hnonneg (y : E) : 0 ≤ H y := by
    have he : V.starProjection y + Vᗮ.starProjection y = y := by
      rw [V.starProjection_orthogonal_val,add_comm,sub_add_cancel]
    have hh : 0 ≤ H (V.starProjection y + Vᗮ.starProjection y) :=
      (hbound (V.orthogonalProjectionOnto y) (Vᗮ.orthogonalProjectionOnto y)).1
    rwa [he] at hh
  have hs : ∀ z ∈ Vᗮ, ∀ s : ℝ, 0 < s → H (s • z) ≤ s * H z := by
    intro z hzz s hpos
    let w : Vᗮ := ⟨z,hzz⟩
    change H ((s • w : Vᗮ) : E) ≤ s * H (w:E)
    rw [hval,hval]
    exact baseSupport_smul_le hk hj w hpos.le
  intro x z
  have hlow := carrier_superadditive μ (cylinder_limit_convex V k hc ht h) hzero hnonneg V
    hp hz (finite_conjugate_power V hc' (by positivity : (0:ℝ) < 1/(k:ℝ)) hl) hs x.property z.property
  have hu : H ((x:E)+(z:E)) ≤ H x + baseSupport J z := by simpa [J] using (hbound x z).2
  rw [hval z] at hlow
  rw [hl x x.property] at hu hlow
  exact le_antisymm hu hlow

end P21481

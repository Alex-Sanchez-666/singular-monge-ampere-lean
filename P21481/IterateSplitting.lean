import P21481.UniformDeterminantGrowth
import P21481.UniformLongGrowth
import P21481.LateAxisEntry
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d]

def AxisSplitting (f : E → ℝ) (L : ℝ → E ≃ₗ[ℝ] E)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) : Prop :=
  ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∃ ν > (0:ℝ),
    (∀ᶠ t : ℝ in atTop, let K := sectionAt univ f t
      (∀ j < k, c * diam K ≤ (p t).l j) ∧
      (p t).l k / (p t).l 0 ≤ D*t^(-ν) ∧
      closedBall 0 (c * diam K) ⊆ (longPlane (p t).w k.val).orthogonalProjectionOnto '' K) ∧
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 W.starProjection)

theorem iterate_splitting (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (p : ∀ t, PrincipalFrame (L t) d)
    (k : Fin d) (hk : 0 < k) {t H B C q η : ℝ}
    (ht : 0 < t) (hh : 1 < H) (hb : 0 < B) (hc : 0 < C) (hq : 0 < q) (he : 0 < η)
    (hi : ∀ s ≥ t, closedBall (a s) 1 ⊆ L s ⁻¹' sectionAt univ f s)
    (ho : ∀ s ≥ t, L s ⁻¹' sectionAt univ f s ⊆ closedBall 0 B)
    (hbig : 2 * (C * B^(d-1)) * B ≤ q)
    (hstart : (p t).l k / (p t).l 0 ≤ η)
    (hstep : ∀ s ≥ t, (p s).l k / (p s).l 0 ≤ η →
      let K := sectionAt univ f s
      Bornology.IsBounded K ∧
      (closedBall 0 ((1/4) * diam K) ⊆ (longPlane (p s).w k.val).orthogonalProjectionOnto '' K) ∧
      (∀ j < k, (1/4) * diam K ≤ B * (p s).l j) ∧
      (∀ j < k, q * (p s).l j ≤ B * (p (H*s)).l j) ∧
      volumeFactor (L (H*s)) ≤ C * q^k.val * volumeFactor (L s)) :
    AxisSplitting f L p k := by
  obtain ⟨ν,hν,D,hD,hdec⟩ := section_axis_decay f hn L a p k hk ht hh hb hc hq he hi ho hbig
    hstart (fun s hs hr => (hstep s hs hr).2.2.2)
  let c : ℝ := min (1/4) ((1/4)/B)
  have hcp : 0 < c := lt_min (by norm_num) (by positivity)
  have hlen (s) (hs : t ≤ s) (hr : (p s).l k / (p s).l 0 ≤ η) (j) (hj : j < k) :
      c * diam (sectionAt univ f s) ≤ (p s).l j := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) diam_nonneg).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀' hb]
    exact (hstep s hs hr).2.2.1 j hj
  refine ⟨c,hcp,D,hD,ν,hν,?_,?_⟩
  · have hz : Tendsto (fun s : ℝ => D*s^(-ν)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hν).const_mul D
    filter_upwards [eventually_ge_atTop t,hz.eventually (eventually_le_nhds he)] with s hs h
    have hr := (hdec s hs).trans h
    exact ⟨hlen s hs hr,hdec s hs,(closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (min_le_left _ _) diam_nonneg)).trans (hstep s hs hr).2.1⟩
  apply section_plane_limit f hn L a p k hk ht hh hb hc hq he hi ho hbig hcp hstart
  intro s hs hr
  refine ⟨?_,(hstep s hs hr).2.2.2⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_left (axis_le_diameter (p s) (hstep s hs hr).1 (hi s hs))
    hcp.le).trans (hlen s hs hr j hj)

end P21481

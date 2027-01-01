import P21481.ShortCoreThreshold
import P21481.ShortDoublingOfCore
import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem short_slice_doubling (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 0 < k.val)
    (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection))
    (hp : ∀ᶠ t in atTop, closedBall 0 (c * diam (sectionAt univ u.f t)) ⊆
      (longPlane (p t).w k.val).orthogonalProjectionOnto '' sectionAt univ u.f t)
    (hl : ∀ᶠ t in atTop, ∀ i < k, c * diam (sectionAt univ u.f t) ≤ (p t).l i)
    (hr : Tendsto (fun t => (p t).l k / (p t).l 0) atTop (𝓝 0)) :
    let S := fun t => κ.real (Vᗮ.subtype ⁻¹' sectionAt univ u.f t)
    Tendsto (fun t : ℝ => S (2*t) / S t) atTop (𝓝 1) := by
  have hcomp (t : ℝ) (h : 0 < t) : IsCompact (sectionAt univ u.f t) :=
    sectionAt_isCompact one_pos h.le (subset_univ _)
      ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  apply short_doubling_of_core μ u.f u.nonneg hcomp (u.section_diameter_positive le_rfl hu)
    L a hf V κ (fun t => longPlane (p t).w k.val) hc ht hp
  intro δ hδ
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hB : 0 < B := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold B
    positivity
  obtain ⟨η,hη,hcore⟩ := short_core_threshold μ hd u hu hB hδ
  let A := 1/(4*(8/δ)*(d:ℝ))
  have hdpos : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [eventually_gt_atTop 0,hl,hr.eventually (eventually_le_nhds hη),
    hr.eventually (eventually_le_nhds (by positivity : 0 < c*A/(4*B))),
    Metric.tendsto_nhds.mp ht _ (by norm_num : (0:ℝ) < 1/2)] with t ht' hlen hsmall hgap hproj
  refine hcore (p t) k hk hsmall ?_ V hproj.le ht' (hf t ht').2
  intro i hi
  have hu' := axis_le_diameter (p t) (hcomp t ht').isBounded (hf t ht').1
  have h := (div_le_div_iff₀ ((p t).pos 0) (by positivity : 0 < 4*B)).mp hgap
  calc
    _ = (p t).l k * (4*B) := by ring
    _ ≤ _ := h
    _ = c*(p t).l 0*A := by ring
    _ ≤ (p t).l i*A := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hu' hc.le).trans (hlen i hi)) hA.le

end P21481

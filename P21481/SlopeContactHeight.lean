import P21481.HeightGainMax
import P21481.CylinderSubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem slope_contact_height {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0) (z : E) :
    ∃ r ∈ Icc (0:ℝ) (f ((2:ℝ) • z)), ∃ y ∈ sectionAt univ f r,
      ⟪y,z⟫ = f z + r := by
  obtain ⟨y,hy⟩ := slopes_nonempty isOpen_univ hc (mem_univ z)
  have hr := (heightGain_max hn hz hy).1
  have h : y ∈ sectionAt univ f (⟪y,z⟫ - f z) := by
    intro w hw
    have hh := hy w hw
    rw [inner_sub_right] at hh
    linarith
  refine ⟨_,⟨hr,?_⟩,y,h,by ring⟩
  have ht := h ((2:ℝ) • z) (mem_univ _)
  rw [real_inner_smul_right] at ht
  linarith [hn z]

theorem limit_contact_sup {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {u a : ℕ → ℝ} {H B : ℝ}
    (hu : Tendsto u atTop (𝓝 H))
    (hg : ∀ v > (0:ℝ), Tendsto (fun n => g n v) atTop (𝓝 (G v)))
    (ha : ∀ n, a n ∈ Icc (0:ℝ) B)
    (hl : ∀ n v, 0 < v → g n v ≤ u n + v)
    (hr : ∀ n v, a n < v → u n + a n ≤ g n v) :
    IsLUB ((fun v => G v - v) '' Ioi (0:ℝ)) H := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact sub_le_iff_le_add.mpr (le_of_tendsto_of_tendsto' (hg v hv)
      (hu.add_const v) (fun n => hl n v hv))
  intro b hb
  by_contra! h
  obtain ⟨r,hr',φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq ha
  let v := r + (H-b)/2
  have hv : r < v := by unfold v; linarith
  have hp := hr'.1.trans_lt hv
  have hl' : H+r ≤ G v := by
    apply le_of_tendsto_of_tendsto ((hu.comp hφ.tendsto_atTop).add ht)
      ((hg v hp).comp hφ.tendsto_atTop)
    filter_upwards [ht.eventually (eventually_lt_nhds hv)] with n hn
    exact hr (φ n) v hn
  have h' : G v - v ≤ b := hb ⟨v,hp,rfl⟩
  unfold v at *
  linarith

end P21481

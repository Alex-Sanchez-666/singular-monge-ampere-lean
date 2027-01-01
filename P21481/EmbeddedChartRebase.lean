import P21481.NormalizeDensity
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem embedded_chart_rebase (W : Submodule ℝ E) {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}
    {X : C(Ioi (0:ℝ), NonemptyCompacts E)} (hx : X ∈ lateFamily U s)
    {b : ℝ} (hb : 0 < b) {f : W → ℝ}
    (he : ∀ v, (X v : Set E) = W.subtype '' sectionAt univ (b • f) v.val)
    {t : ℝ} {A : C(Ioi (0:ℝ), NonemptyCompacts W)} (ha : PhysicalChart f t A) :
    ∃ Y ∈ lateFamily U s, ∀ v, (Y v : Set E) = W.subtype '' (A v : Set W) := by
  have ht := ha.1
  let h : Ioi (0:ℝ) := ⟨b*t,mul_pos hb ht⟩
  have hi : Isometry W.subtype := fun _ _ => rfl
  have hd : diam (X h : Set E) = b * diam (sectionAt univ f t) := by
    rw [he,hi.diam_image,scaled_section hb,diam_smul₀,Real.norm_of_nonneg hb.le,
      show h.val = b*t from rfl,mul_div_cancel_left₀ _ hb.ne']
  obtain ⟨Y,hy,hev⟩ := lateFamily_rebase hx h (by
    rw [hd]; exact mul_pos hb (ha.2.2.1 _ ht))
  refine ⟨Y,hy,fun v => ?_⟩
  rw [hev,hd,he,scaled_section hb,ha.2.2.2]
  simp only [h,mul_assoc,mul_div_cancel_left₀ _ hb.ne']
  have hm (a : ℝ) (S : Set W) : W.subtype '' (a • S) = a • (W.subtype '' S) := by
    ext x
    simp only [mem_image,mem_smul_set]
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
  rw [hm,hm,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hb.ne',mul_one]

end P21481

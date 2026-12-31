import P21481.FlatExponent
import P21481.RangeDimension
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

theorem flat_no_quadratic (K : Submodule ℝ E) {n : E} (hn : n ∈ K) (hu : ‖n‖ = 1)
    {q C c δ : ℝ} (hq : 2 < q) (hc : 0 < c) (hδ : 0 < δ)
    (hsep : ∀ y ∈ X, ‖y-m‖ < δ → c * ‖y-m‖^2 ≤ |⟪n,y-m⟫|)
    (hflat : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y ∈ X, ‖y-m‖ = r ∧
      ‖K.orthogonalProjectionOnto (y-m)‖ ≤ C * r ^ q) : False := by
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,⟨⟨hr,h1⟩,h2⟩,y,hy,he,hp⟩ :=
    (((hpos.and hl).and (flat_power_small (A := C) (sub_pos.mpr hq) hc)).and hflat).exists
  change 0 < r at hr
  have hs := hsep y hy (he.trans_lt h1)
  rw [he,real_inner_comm,← K.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨n,hn⟩ (y-m)] at hs
  have hi := abs_real_inner_le_norm (K.orthogonalProjectionOnto (y-m)) (⟨n,hn⟩ : K)
  rw [show ‖(⟨n,hn⟩ : K)‖ = 1 from hu,mul_one] at hi
  have ht := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hr)
  have heq : r^(q-2) * r^2 = r^q := by
    rw [← Real.rpow_two,← Real.rpow_add hr,sub_add_cancel]
  rw [mul_assoc,heq] at ht
  exact (hs.trans (hi.trans hp)).not_gt ht
end P21481

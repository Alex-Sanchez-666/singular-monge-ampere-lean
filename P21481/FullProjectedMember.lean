import P21481.ProjectedMember
import P21481.FullSpaceWeightConstant
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem ProjectedMember.full [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}
    {X : C(Ioi (0:ℝ), NonemptyCompacts E)} {B : ℝ → NonemptyCompacts E}
    {W : Submodule ℝ E} (h : ProjectedMember μ X B W)
    (ha : X ∈ lateFamily U s)
    (hmin : ∀ Y ∈ lateFamily U s, longDimension X ≤ longDimension Y)
    (hl : longDimension X < Module.finrank ℝ E)
    (hd : ∀ Y ∈ lateFamily U s, LongDomain (longDimension Y) (sectionDomain Y)) :
    longDimension X = Module.finrank ℝ W ∧
    ∃ (G : W → ℝ) (c d : ℝ≥0∞),
      let ν := (Measure.addHaar : Measure W)
      let F := openConjugate univ G
      let K := fun v : ℝ => {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ (univ : Set W) ∧ G p.1 ≤ p.2}}
      ConvexOn ℝ univ G ∧ (∀ v, (X v : Set E) = W.subtype '' K v.val) ∧
      (∀ v > 0, μ (B v : Set E) = c * ν (K v)) ∧
      0 < c ∧ c ≠ ∞ ∧ 0 < d ∧ d ≠ ∞ ∧
      FiniteConjugate univ G ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ slopes univ F 0 = {0} ∧
      ∀ S, MeasurableSet S → c * ν (slopeImage univ F S) =
        d * singularRadialMeasure ν S := by
  obtain ⟨O,G,w,d,ho,hn,hc,he,hk,hv,_,hw,hr,hp,hf,_,hg,h0,hg0,hz,_,hm⟩ := h
  have eq : longDimension X = Module.finrank ℝ W := by
    rw [longDimension,sectionDomain_span W W.closed_of_finiteDimensional ho hn he]
  have hu := least_projected_full ha hmin hd W ho hn hc.1 he
  subst O
  rw [eq] at hl
  have hn' : 0 < ((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.sub_pos_of_lt hl)
  have hconst : w = fun _ => w 0 :=
    funext (full_space_weight_constant hn' hr (fun z => (hw z (mem_univ _)).2))
  refine ⟨eq,G,w 0,d,hc,hk,?_,(hw 0 (mem_univ _)).1,(hw 0 (mem_univ _)).2,
    hp,hf,hg,h0,hg0,hz,?_⟩
  · intro v h
    rw [hv v h,univ_inter,hconst]
    simp
  intro S hs
  have hh := hm S hs
  rw [inter_univ,hconst] at hh
  simpa using hh

end P21481

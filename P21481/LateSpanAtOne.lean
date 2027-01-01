import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

def baseHeight : Ioi (0:ℝ) := ⟨1,show (0:ℝ) < 1 from one_pos⟩

omit [FiniteDimensional ℝ E] in
theorem PhysicalChart.sections {A : C(Ioi (0:ℝ), NonemptyCompacts E)}
    {f : E → ℝ} {t : ℝ} (h : PhysicalChart f t A) :
    ∃ g : E → ℝ, (∀ z, 0 ≤ g z) ∧ sectionAt univ g 1 ⊆ closedBall (0:E) 1 ∧
      ∀ v, (A v : Set E) = sectionAt univ g v.val := by
  obtain ⟨g,hg,hb,he⟩ := chart_normalized_potential h.1 h.2.1 h.2.2.1
  exact ⟨g,hg,hb,fun v => (h.2.2.2 v).trans (he v.val).symm⟩

theorem late_span_at_one {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}
    {C : C(Ioi (0:ℝ), NonemptyCompacts E)} (hc : C ∈ lateFamily U s) :
    Convex ℝ (C baseHeight : Set E) ∧
    Submodule.span ℝ (sectionDomain C) = Submodule.span ℝ (C baseHeight : Set E) := by
  obtain ⟨i,f,t,A,_,_,_,hp,ha⟩ := lateFamily_sequence hc
  choose g hn hb he using fun n => (hp n).sections
  have ht (v : Ioi (0:ℝ)) : Tendsto (fun n => A n v) atTop (𝓝 (C v)) :=
    ((continuous_eval_const v).tendsto C).comp ha
  refine ⟨body_limit_convex (ht baseHeight) (fun n => by rw [he]; exact sectionAt_convex _ _ _),?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    let W := Submodule.span ℝ (C baseHeight : Set E)
    apply (sectionDomain_subset_iff W.closed_of_finiteDimensional).mpr
    intro v x hx
    obtain ⟨p,hp',htp⟩ := body_limit_approx (ht v) hx
    let r := max 1 v.val
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hm : (1/r) • x ∈ (C baseHeight : Set E) := by
      apply body_limit_mem (ht baseHeight) (htp.const_smul (1/r))
      intro n
      have h : p n ∈ (A n v : Set E) := hp' n
      rw [he] at h
      change _ ∈ (A n baseHeight : Set E)
      rw [he]
      exact section_height_contract (fun z _ => hn n z) one_pos (le_max_left _ _)
        (sectionAt_mono (le_max_right 1 v.val) h)
    have hW : (1/r) • x ∈ W := Submodule.subset_span hm
    change x ∈ W
    simpa only [one_div,smul_inv_smul₀ hr.ne'] using W.smul_mem r hW
  exact Submodule.span_mono (fun x hx => subset_closure (mem_iUnion.mpr ⟨baseHeight,hx⟩))

end P21481

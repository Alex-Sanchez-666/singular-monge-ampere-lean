import P21481.ConeExpansion
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem compact_amplitude_bounds {S : Set E} {a : ℝ}
    (hS : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hp : ∀ x ∈ S, 0 < f x) (ha : 0 < a) (ha' : a < 1) :
    ∃ M ε : ℝ, 0 < M ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ S,
      0 ≤ f x ∧ 4*M*ε ≤ f x*a*(1-a) ∧ amplitudeBounds f x M := by
  have h1 : ContinuousOn (fderiv ℝ f) S := fun x hx =>
    ((hf x hx).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) S := fun x hx =>
    (((hf x hx).fderiv_right (m:=∞) (by simp)).fderiv_right
      (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have hn : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) S :=
    ContinuousOn.norm (f := fderiv ℝ (fderiv ℝ f)) h2
  obtain ⟨B,hB⟩ := hS.bddAbove_image (h1.norm.add hn)
  let M := max 1 B
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ f x := by
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨x,hx,hm⟩ := hS.exists_isMinOn h
      (show ContinuousOn f S from fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    exact ⟨f x,hp x hx,fun _ hy => hm hy⟩
  obtain ⟨m,hm,hl⟩ := hmin
  have hpos := sub_pos.mpr ha'
  let ε := min 1 (m*a*(1-a)/(4*M))
  refine ⟨M,ε,hM,by unfold ε; positivity,min_le_left _ _,?_⟩
  intro x hx
  have h : ‖fderiv ℝ f x‖ + ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M :=
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  refine ⟨(hp x hx).le,?_,(le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))).trans h,
    (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ f x))).trans h⟩
  rw [mul_comm (4*M)]
  exact ((le_div_iff₀ (by positivity : 0 < 4*M)).mp (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl x hx) ha.le) hpos.le)
end P21481

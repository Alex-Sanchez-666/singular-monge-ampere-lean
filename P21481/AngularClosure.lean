import P21481.AngularBound
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularSublevel_bounded {d : ℕ} (hd : 2*l = d+(a+1))
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hl : a ≤ l)
    (hp : ∀ w ∈ W, 1 ≤ angularEuler a f D w) :
    Bornology.IsBounded (rankSublevel (sectionCone e W) (angularRank e l a f D)) := by
  apply (isBounded_ball (x:=(0:E)) (r:=1)).subset
  exact fun y hy => mem_ball_zero_iff.mpr (angularSublevel_bound hd he ho hl hp hy).2.2

theorem angularSublevel_closure {d : ℕ} (hd : 2*l = d+(a+1))
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hl : a ≤ l)
    (hp : ∀ w ∈ W, 1 ≤ angularEuler a f D w)
    (hk : ∀ M : ℝ, IsClosed {w ∈ W | angularEuler a f D w ≤ M}) :
    closure (rankSublevel (sectionCone e W) (angularRank e l a f D)) ⊆
      insert 0 (sectionCone e W) := by
  let X := rankSublevel (sectionCone e W) (angularRank e l a f D)
  intro z hz
  by_cases h : z = 0
  · exact .inl h
  have hz' : z ∈ closure X := hz
  have hb : 0 ≤ ⟪e,z⟫ := closure_minimal
    (show X ⊆ {p | 0 ≤ ⟪e,p⟫} from fun _ hu => hu.1.1.le)
    (isClosed_le continuous_const (innerSL ℝ e).continuous) hz'
  have hb' : 0 < ⟪e,z⟫ := by
    have hi : (‖z‖^2)^l ≤ ⟪e,z⟫^(a+1) := closure_minimal
      (show X ⊆ {p | (‖p‖^2)^l ≤ ⟪e,p⟫^(a+1)} from
        fun _ hu => (angularSublevel_bound hd he ho hl hp hu).1.le)
      (isClosed_le (by fun_prop) (by fun_prop)) hz'
    rcases hb.eq_or_lt with h0|h0
    · rw [← h0,zero_pow (by omega)] at hi
      exact (hi.not_gt (by positivity)).elim
    exact h0
  refine .inr ⟨hb',?_⟩
  let r := ‖z‖/2
  have hr : 0 < r := by unfold r; positivity
  let K := {w ∈ W | angularEuler a f D w ≤ (r^d)⁻¹}
  suffices sectionAngle V e z ∈ K from this.1
  have ha : ContinuousAt (sectionAngle V e) z :=
    ((innerSL ℝ e).continuous.continuousAt.inv₀ hb'.ne').smul
      V.orthogonalProjectionOnto.continuous.continuousAt
  by_contra hn
  have hf := mem_closure_iff_frequently.mp hz'
  have hrz : r < ‖z‖ := half_lt_self (norm_pos_iff.mpr h)
  obtain ⟨p,hp',hrp,hout⟩ := (hf.and_eventually
    ((continuous_norm.continuousAt.eventually (lt_mem_nhds hrz)).and
      (ha.eventually ((hk _).isOpen_compl.eventually_mem hn)))).exists
  apply hout
  refine ⟨hp'.1.2,?_⟩
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (le_of_lt hrp) _)
    (zero_le_one.trans (hp _ hp'.1.2))).trans
      (angularSublevel_bound hd he ho hl hp hp').2.1.le
end P21481

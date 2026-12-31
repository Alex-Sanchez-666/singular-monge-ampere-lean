import P21481.PotentialComparison
import P21481.RoundTailHeight
import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- Locally uniform convergence of round limiting sections controls the
potentials uniformly on each compact rank set. -/
theorem round_potential_limit {u : ℕ → E → ℝ} {f : E → ℝ}
    (hc : ∀ i, ConvexOn ℝ univ (u i)) (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    (fc : ConvexOn ℝ univ f) (fnn : ∀ z, 0 ≤ f z) (f0 : f 0 = 0)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i v, 0 < v → (A i v:Set E) = sectionAt univ (u i) v)
    (hb : ∀ v > 0, (B v:Set E) = sectionAt univ f v)
    (hA : TendstoLocallyUniformlyOn A B atTop (Ioi 0))
    {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (h : ∀ v > 0, (B v:Set E) = closedBall 0 (r * v ^ ((d:ℝ)+1)⁻¹)) :
    TendstoLocallyUniformly u f atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε/3
  have hd' : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hm,hcut⟩ := round_tail_height hd r R δ
  have hp := hd'.trans_le hm
  let η := min 1 (δ/R)
  have hη : 0 < η := by unfold η; positivity
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (hA.mono (show Icc δ M ⊆ Ioi 0 from fun _ hv => hd'.trans_le hv.1))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu η hη] with i hi
  intro x hx
  have he (v) (hv : v ∈ Icc δ M) : dist (B v) (A i v) ≤ η := (hi v hv).le
  have he' (v) (hv : v ∈ Icc δ M) : dist (A i v) (B v) ≤ η := by
    rw [dist_comm]; exact he v hv
  have hx' := hbound x hx
  have hl := (gain_ball_bound (h M hp) x).trans
    (mul_le_mul_of_nonneg_left hx' (by positivity))
  have ht : bodyGain (A i M) x 0 < M := by
    have hh := mul_le_mul ((he' M ⟨hm,le_rfl⟩).trans (min_le_left _ _)) hx'
      (norm_nonneg _) zero_le_one
    linarith [bodyGain_le_dist (A i M) (B M) x 0]
  have hu' := potential_comparison (hc i) (hn i) (h0 i) (A i) B (ha i) hb hd' hm he' x ht
  have hf := potential_comparison fc fnn f0 B (A i) hb (ha i) hd' hm he x (by linarith)
  have hs : η * ‖x‖ ≤ δ := (mul_le_mul_of_nonneg_left hx' hη.le).trans
    ((le_div_iff₀ hR).mp (min_le_right _ _))
  rw [Real.dist_eq,abs_lt]
  unfold δ at hu' hf hs
  constructor <;> linarith

end P21481

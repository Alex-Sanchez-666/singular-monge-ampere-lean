import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
Compactness and convergence of regions in Lemma regions of arXiv:2612.45031.
The relation is abstract. Its closed graph and locally bounded values remain
inputs to be proved for the manuscript's subdifferential.
-/
namespace P21481
open Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Union of the relation's values over a closed rank ball. -/
def slopeRegion (S : E → Set E) (a : ℝ) : Set E :=
  {y | ∃ x, ‖x‖ ≤ a ∧ y ∈ S x}

theorem slopeRegion_mono (S : E → Set E) {a b : ℝ} (hab : a ≤ b) :
    slopeRegion S a ⊆ slopeRegion S b := by
  rintro y ⟨x, hx, hy⟩
  exact ⟨x, hx.trans hab, hy⟩

theorem zeroValue_subset_slopeRegion (S : E → Set E) {a : ℝ} (ha : 0 ≤ a) :
    S 0 ⊆ slopeRegion S a := by
  intro y hy
  exact ⟨0, by simpa using ha, hy⟩

theorem slopeRegion_zero (S : E → Set E) : slopeRegion S 0 = S 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, hy⟩
    have : x = 0 := norm_eq_zero.mp (le_antisymm hx (norm_nonneg x))
    simpa [this] using hy
  · intro hy
    exact zeroValue_subset_slopeRegion S le_rfl hy

variable [ProperSpace E]

/-- A locally bounded closed relation has compact images of smaller closed balls. -/
theorem isCompact_slopeRegion (S : E → Set E) {R M a : ℝ}
    (hgraph : IsClosed {p : E × E | p.2 ∈ S p.1})
    (hbounded : ∀ x, ‖x‖ ≤ R → ∀ y ∈ S x, ‖y‖ ≤ M)
    (ha : a ≤ R) : IsCompact (slopeRegion S a) := by
  let G : Set (E × E) :=
    (closedBall (0 : E) a ×ˢ closedBall (0 : E) M) ∩ {p | p.2 ∈ S p.1}
  have hG : IsCompact G :=
    ((isCompact_closedBall (0 : E) a).prod (isCompact_closedBall (0 : E) M)).inter_right hgraph
  have heq : Prod.snd '' G = slopeRegion S a := by
    ext y
    constructor
    · rintro ⟨⟨x, z⟩, ⟨⟨hx, hz⟩, hs⟩, rfl⟩
      exact ⟨x, by simpa using hx, hs⟩
    · rintro ⟨x, hx, hy⟩
      refine ⟨(x, y), ⟨⟨?_, ?_⟩, hy⟩, rfl⟩
      · simpa using hx
      · simpa using hbounded x (hx.trans ha) y hy
  rw [← heq]
  exact hG.image continuous_snd

/-- Uniform one-sided Hausdorff estimate as the rank radius tends to zero. -/
theorem slopeRegion_infDist_small (S : E → Set E) {R M : ℝ} (hR : 0 < R)
    (hgraph : IsClosed {p : E × E | p.2 ∈ S p.1})
    (hbounded : ∀ x, ‖x‖ ≤ R → ∀ y ∈ S x, ‖y‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a, 0 ≤ a → a < δ → ∀ y ∈ slopeRegion S a,
      infDist y (S 0) < ε := by
  let G : Set (E × E) :=
    ((closedBall (0 : E) R ×ˢ closedBall (0 : E) M) ∩
      {p | p.2 ∈ S p.1}) ∩ {p | ε ≤ infDist p.2 (S 0)}
  have hG : IsCompact G :=
    (((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) M)).inter_right
      hgraph).inter_right (isClosed_le continuous_const
        ((continuous_infDist_pt (S 0)).comp continuous_snd))
  have hzero : (0 : E) ∈ (Prod.fst '' G)ᶜ := by
    rintro ⟨⟨x,y⟩, ⟨⟨_, hy⟩, he⟩, hx⟩
    change x = 0 at hx
    have hy0 : y ∈ S 0 := hx ▸ hy
    have : ε ≤ 0 := by simpa [infDist_zero_of_mem hy0] using he
    exact (not_le_of_gt hε) this
  obtain ⟨δ, hδ, hball⟩ :=
    isOpen_iff.mp (hG.image continuous_fst).isClosed.isOpen_compl 0 hzero
  refine ⟨min R δ, lt_min hR hδ, ?_⟩
  intro a ha had y hy
  rcases hy with ⟨x, hx, hy⟩
  by_contra! he
  have hxa : ‖x‖ ≤ R := hx.trans (le_of_lt ((lt_min_iff.mp had).1))
  have hxδ : x ∈ ball (0 : E) δ := by
    simpa using hx.trans_lt (lt_min_iff.mp had).2
  apply hball hxδ
  exact ⟨(x,y), ⟨⟨⟨by simpa using hxa, by simpa using hbounded x hxa y hy⟩,
    hy⟩, he⟩, rfl⟩

/-- The closed-ball regions converge to the zero-rank fiber in Hausdorff distance. -/
theorem tendsto_hausdorffDist_slopeRegion (S : E → Set E) {R M : ℝ} (hR : 0 < R)
    (hgraph : IsClosed {p : E × E | p.2 ∈ S p.1})
    (hbounded : ∀ x, ‖x‖ ≤ R → ∀ y ∈ S x, ‖y‖ ≤ M) :
    Filter.Tendsto (fun a : ℝ => hausdorffDist (slopeRegion S a) (S 0))
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := slopeRegion_infDist_small S hR hgraph hbounded (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro a ha had
  have ha0 : 0 ≤ a := ha
  have had' : a < δ := by simpa [Real.dist_eq, abs_of_nonneg ha0] using had
  have hh : hausdorffDist (slopeRegion S a) (S 0) ≤ ε / 2 :=
    hausdorffDist_le_of_infDist (le_of_lt (half_pos hε))
      (fun y hy => le_of_lt (hs a ha0 had' y hy))
      (fun y hy => by
        rw [infDist_zero_of_mem (zeroValue_subset_slopeRegion S ha0 hy)]
        exact le_of_lt (half_pos hε))
  simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using
    hh.trans_lt (half_lt_self hε)

end P21481

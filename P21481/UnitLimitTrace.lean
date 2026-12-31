import P21481.NormalizedReplacementAtUnit
import P21481.NormalizedApproximationLimit
import P21481.ReplacementLimitTrace
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem unit_limit_trace (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderModulus E)
    (hd : 1 < Module.finrank ℝ E) {u : ℕ → EntirePotential μ} {Z : E → ℝ} {a ε : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ i, 0 < a i)
    (ht : Tendsto (fun i => ε i / a i) atTop (𝓝 0))
    (he : ∀ i, 0 ≤ ε i) (hu : ∀ i, (u i).Pinched (ε i))
    {θ : E} (hθ : ‖θ‖ = 1) {K : ℝ} (hk : 0 < K) :
    let d := Module.finrank ℝ E
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    (∀ i y, y ∈ ball θ (1/4) → |(u i).f y - W y| ≤ K*a i) →
    (∀ y ≠ (0:E), Tendsto (fun i => ((u i).f y - W y)/a i) atTop (𝓝 (Z y))) →
    ContDiffAt ℝ 2 Z θ ∧ (∑ i, lineSecond Z θ (stdOrthonormalBasis ℝ E i)) +
      ((d:ℝ)-1)*lineSecond Z θ θ = 0 := by
  intro d W hb hz
  obtain ⟨δ,hδ,s,hs,C,_,h0,h⟩ := normalized_replacement_at_unit μ dir cmp reg sch hd hθ hk
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((ha.eventually (gt_mem_nhds hδ)).and (ht.eventually (gt_mem_nhds zero_lt_one)))
  let j := fun i : ℕ => N+i
  have hj : StrictMono j := fun _ _ hij => Nat.add_lt_add_left hij N
  have hi (i) : ε (j i) ≤ a (j i) := by
    have hh := (hN (j i) (Nat.le_add_right _ _)).2
    simpa using (div_le_iff₀ (hp (j i))).mp hh.le
  choose V hv using fun i =>
    h (a (j i)) ⟨hp _,(hN (j i) (Nat.le_add_right _ _)).1.le⟩
      (ε (j i)) ⟨he _,hi i⟩ _ (hu (j i)) (hb (j i))
  let U := fun i => (a (j i))⁻¹ • (V i - W)
  have hl (y : E) (hy : y ∈ ball θ s) : Tendsto (fun i => U i y) atTop (𝓝 (Z y)) := by
    have hn : y ≠ 0 := fun h' => h0 (h' ▸ hy)
    exact normalized_approximation_limit (a := a ∘ j) (ε := ε ∘ j)
      (f := fun i => (u (j i)).f y) (g := fun i => V i y) (w := W y)
      (fun i => hp _) (ht.comp hj.tendsto_atTop) (fun i => (hv i y hy).1)
      ((hz y hn).comp hj.tendsto_atTop)
  obtain ⟨hc,φ,hφ,hh⟩ := local_hessian_compact hs (u := U) (C := C)
    (fun i y hy => (hv i y hy).2.2.2) hl
  refine ⟨hc,?_⟩
  have hh' := replacement_limit_trace (show 0 < d by unfold d; omega) rfl
    (inv_pos.mp (ball_density_pos μ)) one_pos hθ isOpen_ball
    (by rw [one_smul]; exact mem_ball_self hs : (1:ℝ) • θ ∈ ball θ s) h0
    (Z := Z) (V := V ∘ φ) (a := a ∘ j ∘ φ) (by rwa [one_smul])
    (ha.comp (hj.comp hφ).tendsto_atTop) (fun i => hp _) (Eventually.of_forall fun i y hy =>
      ⟨(hv (φ i) y hy).2.1,(hv (φ i) y hy).2.2.1⟩) (by rw [one_smul]; exact hh)
  simpa only [one_smul] using hh'

end P21481

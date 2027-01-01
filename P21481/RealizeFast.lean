import P21481.RealizeFastHigher
import P21481.ExactSplitSphereProfile
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NeZero (Module.finrank ℝ E)]

/-- Proposition `pr:fast` for any prescribed nonzero proper subspace. -/
theorem realize_fast
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hw : AlexandrovWeakContinuity (volume : Measure E))
    (hst : BallAlexandrovStability (volume : Measure E))
    (hdir : AlexandrovDirichlet (volume : Measure E))
    (hcmp : AlexandrovZeroComparison (volume : Measure E))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k)
    (hk : 0 < k) (hd : k < Module.finrank ℝ E) :
    ∃ u : EntirePotential (volume : Measure E), u.ν = singularRadialMeasure volume ∧
      OrderedBlocks V u.f ∧
      TendstoLocallyUniformly (fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R)
        (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop ∧
      (2 ≤ k → ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ (x : V) (z : Vᗮ),
        a*(1+‖x‖^(1+1/(k:ℝ))+‖z‖) ≤ 1+u.f ((x:E)+(z:E)) ∧
        1+u.f ((x:E)+(z:E)) ≤ b*(1+‖x‖^(1+1/(k:ℝ))+‖z‖)) := by
  by_cases h2 : 2 ≤ k
  · obtain ⟨u,hu,ho,hl,hb⟩ := realize_fast_higher ae be alex bl bm' bm hw hst hdir hcmp V hv h2 hd
    exact ⟨u,hu,ho,hl,fun _ => hb⟩
  have hv' := V.finrank_add_finrank_orthogonal
  let : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  let : Nontrivial ↥(Vᗮ) := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ ↥(Vᗮ))
  obtain ⟨e,he⟩ := exists_norm_eq V zero_le_one
  obtain ⟨g,hg⟩ := exists_norm_eq ↥(Vᗮ) zero_le_one
  obtain ⟨u,hu,ho,_,hn⟩ := ordered_entire_solution hst hdir hcmp V e.property g.property he hg
  obtain ⟨j,hj,⟨L,a,hf,hp⟩,hs⟩ := exact_nonradial_split volume ae be alex bl bm' bm
    (by omega) u hu (hn _ _)
  let p := fun t => Classical.choice (hp t)
  have hsplit := hs L a hf p
  have hz : u.Pinched 0 := by intro S _; simp [hu]
  obtain ⟨heq,hlim⟩ := ordered_split_plane alex bl bm' bm u hz V ho L a hf p j hj hsplit
  refine ⟨u,hu,ho,?_,fun h => (h2 h).elim⟩
  rw [hv.symm.trans heq]
  exact exact_split_sphere_profile alex bl bm' bm u hz L a hf p j hj hsplit V heq hlim

end P21481

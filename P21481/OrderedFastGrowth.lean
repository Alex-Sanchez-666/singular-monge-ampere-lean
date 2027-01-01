import P21481.OrderedProjectionPlane
import P21481.FastBoxEstimate
import P21481.CylinderOfLiouville
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem ordered_profile_plane (V W : Submodule ℝ E)
    {f : E → ℝ} (hn : ∀ x, 0 ≤ f x) (h : OrderedBlocks V f)
    {k : ℕ} (hw : Module.finrank ℝ W = k) (hk : 0 < k) (hd : k < Module.finrank ℝ E)
    (hp : TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x) / sphereMaximum f R)
      (fun x => ‖W.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop) :
    W = V := by
  have ht : W ≠ ⊤ := by
    intro he
    rw [he,finrank_top] at hw
    omega
  have hb : W ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hw
    omega
  exact ordered_projection_plane V W ht hb (by positivity : 0 < 1+1/(k:ℝ))
    (h.limit hn (H:=fun x => ‖W.orthogonalProjectionOnto x‖^(1+1/(k:ℝ)))
      (fun x => hp.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)))

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ordered_fast_growth (hw : AlexandrovWeakContinuity (volume : Measure E))
    (u : EntirePotential (volume : Measure E)) (hu : u.ν = singularRadialMeasure volume)
    (V : Submodule ℝ E) (h : OrderedBlocks V u.f)
    (W : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ W = k)
    (hk : 2 ≤ k) (hd : k < Module.finrank ℝ E)
    (hg : ∃ a > (0:ℝ), ∃ b : ℝ, ∀ᶠ R : ℝ in atTop,
      a * R^(1+1/(k:ℝ)) ≤ sphereMaximum u.f R ∧
      sphereMaximum u.f R ≤ b * R^(1+1/(k:ℝ)))
    (hp : TendstoLocallyUniformly (fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R)
      (fun x => ‖W.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop)
    (hs : ∃ J : Set Wᗮ, IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (slopeImage univ u.f univ) = (W : Set E) + Wᗮ.subtype '' J) :
    W = V ∧ ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ (x : V) (z : Vᗮ),
      a*(1+‖x‖^(1+1/(k:ℝ))+‖z‖) ≤ 1+u.f ((x:E)+(z:E)) ∧
      1+u.f ((x:E)+(z:E)) ≤ b*(1+‖x‖^(1+1/(k:ℝ))+‖z‖) := by
  have he := ordered_profile_plane V W u.nonneg h hv (by omega) hd hp
  subst W
  obtain ⟨hj,_,hi,_,hl⟩ := cylinder_of_liouville hw u one_pos (by simpa using hu)
    V hv hk hg hp hs
  exact ⟨rfl,fast_box_estimate V hv hk u hu h.even hj hi hl⟩

end P21481

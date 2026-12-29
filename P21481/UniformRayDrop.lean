import Mathlib.Topology.UniformSpace.Dini
import P21481.Contact
import P21481.Support
open Filter Metric Set Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {θ : E}

theorem translate_zero_ray (hc : ConvexOn ℝ univ u)
    (hz : ∀ t : ℝ, 0 ≤ t → u (t • θ) = 0) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    u (x+t • θ) ≤ u x := by
  obtain ⟨y,hy⟩ := slopes_nonempty isOpen_univ hc (mem_univ (x+t • θ))
  have h := supporting_slope_zero_ray (fun z => hy z (mem_univ _)) hz
  have hs := hy x (mem_univ x)
  rw [show x - (x+t • θ) = -(t • θ) by abel,inner_neg_right,real_inner_smul_right] at hs
  linarith [mul_nonpos_of_nonneg_of_nonpos ht h]

/-- Uniform decay of the drop on a fixed compact transverse section. -/
theorem uniform_ray_drop (hc : ConvexOn ℝ univ u) (hn : ∀ x, 0 ≤ u x)
    (hz : ∀ t : ℝ, 0 ≤ t → u (t • θ) = 0) {K : Set E} (hk : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ K, ∀ s : ℝ, u (z+R • θ) - u (z+s • θ) ≤ ε := by
  let F := fun (t : ℝ) (z : E) => u (z+t • θ)
  let g := fun z => ⨅ t : ℝ, F t z
  have ha (z : E) : Antitone (fun t => F t z) := by
    intro a b hab
    have h := translate_zero_ray hc hz (z+a • θ) (sub_nonneg.mpr hab)
    rw [sub_smul,show z+a • θ+(b • θ-a • θ) = z+b • θ by abel] at h
    exact h
  have hb (z : E) : BddBelow (range fun t => F t z) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hn _
  have ht (z : E) : Tendsto (fun t => F t z) atTop (𝓝 (g z)) :=
    tendsto_atTop_ciInf (ha z) (hb z)
  have hg : ConvexOn ℝ univ g := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b h₁ h₂ hab
    apply le_of_tendsto_of_tendsto (ht (a • x + b • y))
      (((ht x).const_smul a).add ((ht y).const_smul b))
    filter_upwards with t
    have he : a • x + b • y + t • θ = a • (x+t • θ) + b • (y+t • θ) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
    unfold F
    rw [he]
    exact hc.2 (mem_univ _) (mem_univ _) h₁ h₂ hab
  have hu := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hu' : TendstoUniformlyOn F g atTop K :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto hk
      (fun t => (hu.comp (continuous_id.add continuous_const)).continuousOn)
      (fun z _ => ha z) ((hg.continuousOn isOpen_univ).mono (subset_univ _)) (fun z _ => ht z)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu' ε hε] with R hR
  intro z hz' s
  have h := hR z hz'
  rw [Real.dist_eq] at h
  have hl : g z ≤ F s z := ciInf_le (hb z) s
  change F R z - F s z ≤ ε
  linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
end P21481

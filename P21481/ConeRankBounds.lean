import P21481.ScaledNorm
import P21481.AngularGradientValue
import P21481.ConeCalculus
open Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e : E} {W : Set V}
  {a l : ℕ} {τ : ℝ}

noncomputable def coneScale (e : E) (l a : ℕ) (W : Set V) (y : E) : ℝ :=
  angularWeight e l a y / (1-gaugeSq W (sectionAngle V e y))^((l:ℝ)⁻¹)

theorem cone_rank_bounds (ha : 0 < a) (hl : a < l) (htau : 0 < τ)
    (he' : ‖e‖ = 1) (heV : e ∈ Vᗮ)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
    let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
    let S := coneScale e l a W
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ sectionCone e W,
      0 < S y ∧ c*S y ≤ ‖F y‖ ∧ ‖F y‖ ≤ C*S y := by
  intro k F S
  let b := (l:ℝ)⁻¹
  have hl' : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := inv_lt_one_of_one_lt₀ hl'
  let q := gaugeSq W
  obtain ⟨hs,_,_,_,_,_⟩ := gaugeSq_bounds hc (ho.mem_nhds h0)
    (hw.isBounded.subset subset_closure) (curved_of_geometry ho hc h0 hgeom)
  have hW := gaugeSq_sublevel ho hc h0
  have hq : ∀ z ∈ W, q z < 1 := fun z hz => (hW z).mp hz
  have ht : Continuous q := (continuous_gauge hc (ho.mem_nhds h0)).pow 2
  have hne (z : V) (h : 0 < q z) : z ≠ 0 := by intro he; simp [he,q,gaugeSq] at h
  have hs' := fun z h => hs z (hne z h)
  have hk : ContDiffOn ℝ ∞ k W :=
    fun z h => (coneKernel_smooth ht hb hs' (hq z h)).contDiffWithinAt
  have hp : ∀ z ∈ W, 0 ≤ k z := fun z _ => (coneKernel_positive _ _ z).le
  obtain ⟨m,hm,he⟩ := coneKernel_edge hq hw hb
  obtain ⟨c,C,hc',hC,hsize⟩ := angular_size_bounds ha (show 2 ≤ l by omega) hm
    ho hw hc h0 hk hp hW ht hs' (gaugeSq_scale W) he htau
  obtain ⟨M,_,hM,_,hval⟩ := angular_gradient_and_value a hb hb' ho hw hc h0 hgeom
  let A := 4*(l:ℝ)*((l:ℝ)-a)
  have hA : 0 ≤ A := by
    have : (a:ℝ) < l := by exact_mod_cast hl
    unfold A
    positivity
  refine ⟨Real.sqrt c, Real.sqrt (C+A*(1+τ*M)^2),by positivity,by positivity,?_⟩
  intro y hy
  let w := sectionAngle V e y
  have hpos : 0 < angularWeight e l a y := div_pos (rayMono_pos hy.1 _ _) hy.1
  have hd : 0 < 1-q w := sub_pos.mpr (hq w hy.2)
  have hd' := Real.rpow_pos_of_pos hd b
  have hd1 : (1-q w)^b ≤ 1 :=
    Real.rpow_le_one hd.le (sub_le_self _ (show 0 ≤ q w from sq_nonneg _)) hb.le
  have hu : ⟪e,y⟫^2/‖y‖^2 ≤ 1 := by
    have hh := real_inner_le_norm e y
    rw [he',one_mul] at hh
    exact div_le_one_of_le₀ (pow_le_pow_left₀ hy.1.le hh _) (sq_nonneg _)
  obtain ⟨h1,h2,_⟩ := hval w hy.2
  have hf : 0 ≤ coneFactor a τ k w := add_nonneg zero_le_one (mul_nonneg htau.le h1)
  have hf' : coneFactor a τ k w ≤ 1+τ*M :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 htau.le)
  exact ⟨div_pos hpos hd',scaled_norm_comparison (norm_nonneg (F y)) hpos hd' hd1
    (by positivity) hu hf hf' hA hc' (hsize w hy.2)
    (conePotential_calculus l ha τ he' heV ho hc h0 hk hy).2⟩
end P21481

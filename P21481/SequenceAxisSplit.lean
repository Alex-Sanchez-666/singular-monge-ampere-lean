import P21481.OriginalAxisEntry
import P21481.SectionFrames
import P21481.SplitHeight
import P21481.UniformDeterminantGrowth
import P21481.UniformLongGrowth
import P21481.LateAxisEntry
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem sequence_axis_split
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) {ξ : ℝ} (hx : 0 < ξ)
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (ht : Tendsto ε atTop (𝓝 0)) (hp : ∀ i, (u i).Pinched (ε i))
    (hl : ∀ i, ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ (u i).f t) ≤
      B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) :
    ∃ i, HasAxisSplit (u i).f := by
  obtain ⟨s,k,hs,hk,⟨X,hX,hkX⟩,hm,hprof⟩ := least_axis_profile alex bl bm' u he ht bm hd hp hx hl
  let d := Module.finrank ℝ E
  let B := 2*(d:ℝ)
  let C := 2*B^d*8^k.val
  have hd' : 0 < d := Nat.zero_lt_of_lt hd
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨H,hH,hbig⟩ := split_height d k.val B C
  have hH' := zero_lt_one.trans hH
  let v : Ioi (0:ℝ) := ⟨H,hH'⟩
  have hr := fun Y hy hyk => (hprof Y hy hyk).1
  obtain ⟨N,T,hT,η,hη,ha⟩ := uniform_axis_ball k hs hb hm (by
    intro Y hy hyk
    simpa only [show baseHeight.val = 1 from rfl,Real.one_rpow,mul_one] using hr Y hy hyk baseHeight)
  obtain ⟨M,V,hV,δ,hδ,hg⟩ := uniform_long_growth k hs hb hm hr hk v hH.le
  obtain ⟨P,W,hW,ζ,hζ,hdet⟩ := uniform_determinant_growth bm hd u he ht hp k hs hb hm hr
    k.isLt (fun Y hy hyk => (hprof Y hy hyk).2) hH'
  have hsmall := lt_min hη (lt_min hδ hζ)
  obtain ⟨i,hi,t,ht',hts,hstart⟩ := original_axis_entry k u hs hX hkX hb hsmall
    (max N (max M P)) (max T (max V W))
  obtain ⟨hN,hM,hP⟩ := (show N ≤ i ∧ M ≤ i ∧ P ≤ i by simpa only [max_le_iff] using hi)
  refine ⟨i,k,hk,section_frames_exist _ (he i) (hp i),?_⟩
  intro L a hL p
  have hin := fun r (h : t ≤ r) => (hL r (ht'.trans_le h)).1
  have hout := fun r (h : t ≤ r) => (hL r (ht'.trans_le h)).2
  have hq : 0 < H^((k.val:ℝ)+1)⁻¹/8 := by positivity
  apply iterate_splitting _ (u i).nonneg L a p k (show 0 < k from hk)
    ht' hH hb hc hq hsmall hin hout hbig (hstart _ (p t) _ (hin t le_rfl) (hout t le_rfl))
  intro r hr' hρ
  have hf : (u i).f ∈ rotatedInputs (u i) := ⟨LinearIsometryEquiv.refl ℝ E,rfl⟩
  have data (z : ℝ) (hz : t ≤ z) : Bornology.IsBounded (sectionAt univ (u i).f z) ∧
      ∃ A, PhysicalChart (u i).f z A :=
    ⟨(sectionAt_isCompact one_pos (ht'.trans_le hz).le (subset_univ _)
      (((u i).convex.continuousOn isOpen_univ).mono (subset_univ _))).isBounded,
      physical_chart_exists (ht'.trans_le hz) (u i).nonneg ((u i).section_diameter_positive (he i) (hp i))⟩
  obtain ⟨hbd,hchart⟩ := data r hr'
  have hnext := hr'.trans (le_mul_of_one_le_left (ht'.trans_le hr').le hH.le)
  obtain ⟨hbd',hchart'⟩ := data _ hnext
  have hscale (b : ℝ) (h : b ≤ max T (max V W)) : b*s i ≤ r :=
    (mul_le_mul_of_nonneg_right h (hs i).le).trans (hts.trans hr')
  have h₁ := hscale T (le_max_left _ _)
  have h₂ := hscale V (le_max_of_le_right (le_max_left _ _))
  have h₃ := hscale W (le_max_of_le_right (le_max_right _ _))
  rw [le_min_iff,le_min_iff] at hρ
  obtain ⟨h₄,h₅,h₆⟩ := hρ
  obtain ⟨hproj,hlen⟩ := ha i hN _ hf r h₁ hchart _ (p r) _ hbd (hin _ hr') (hout _ hr') h₄
  have hlong := hg i hM _ hf r h₂ hchart _ (p r) _ hbd (hin _ hr') (hout _ hr') h₅
    hbd' hchart' _ (p (H*r)) _ (hin _ hnext) (hout _ hnext)
  exact ⟨hbd,hproj,hlen,hlong.2,hdet i hP _ hf r h₃ hchart _ (p r) _ hbd (hin _ hr')
    (hout _ hr') h₆ _ _ (hin _ hnext) (hout _ hnext)⟩

end P21481

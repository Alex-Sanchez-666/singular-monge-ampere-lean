import P21481.LimitFunctionalAC
import P21481.ConcaveRightDerivative
import P21481.LimitSupportConcave
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem limit_support_ratio (u : ℕ → E → ℝ) (hn : ∀ i z, 0 ≤ u i z)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) (θ : E)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s * bodyGain (B t) θ 0 ≤ t * bodyGain (B s) θ 0 := by
  have ht := hs.trans_le hst
  have H (v : ℝ) (hv : 0 < v) := bodyGain_tendsto 0 (hA v hv)
    (tendsto_const_nhds (x := θ)) (bodyGain_rank_continuous _ _).continuousAt
  apply le_of_tendsto_of_tendsto ((H t ht).const_mul s) ((H s hs).const_mul t)
  refine Eventually.of_forall fun i => ?_
  obtain ⟨y,hy,he⟩ := (bodyGain_greatest (A i t) θ 0).1
  rw [ha i t ht] at hy
  have hm : (s/t) • y ∈ (A i s : Set E) := by
    rw [ha i s hs]
    intro z hz
    rw [real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (hy z hz) (div_pos hs ht).le,
      mul_le_mul_of_nonneg_right ((div_le_one ht).mpr hst) (hn i z),div_mul_cancel₀ s ht.ne']
  have hi : ⟪(s/t) • y,θ⟫ - 0 ≤ bodyGain (A i s) θ 0 :=
    (bodyGain_greatest (A i s) θ 0).2 ⟨_,hm,rfl⟩
  change ⟪y,θ⟫ - 0 = _ at he
  rw [real_inner_smul_left,sub_zero,div_mul_eq_mul_div,div_le_iff₀ ht] at hi
  dsimp only
  rw [← he,sub_zero,mul_comm t]
  exact hi

end P21481

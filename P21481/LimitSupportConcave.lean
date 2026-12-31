import P21481.BodyGainLimit
import P21481.BodyGainRank
import P21481.BodyGainRadial
import P21481.HeightGainConcave
import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem limit_support_concave [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z)
    {R : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) R)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) (θ : E) :
    ConcaveOn ℝ (Ioi 0) (fun t => bodyGain (B t) θ 0) := by
  have ht (t : ℝ) (h : 0 < t) :
      Tendsto (fun i => heightGain (u i) θ t) atTop (𝓝 (bodyGain (B t) θ 0 - t)) := by
    have e : bodyGain (B t) θ t = bodyGain (B t) θ 0 - t := by
      simpa using bodyGain_radial (B t) θ zero_le_one t
    rw [← e]
    apply (bodyGain_tendsto t (hA t h) (tendsto_const_nhds (x := θ))
      (bodyGain_rank_continuous _ _).continuousAt).congr'
    filter_upwards with i
    simp only [bodyGain,heightGain,ha i t h]
  refine ⟨convex_Ioi _,?_⟩
  intro v hv w hw a b ha' hb' hab
  have hc := convex_Ioi (𝕜 := ℝ) (0:ℝ) hv hw ha' hb' hab
  have hle := le_of_tendsto_of_tendsto
    (((ht v hv).const_mul a).add ((ht w hw).const_mul b))
    (ht _ hc) (Eventually.of_forall (fun i => (heightGain_concave (hn i) (hb i) θ).2
      (show v ∈ Ici (0:ℝ) from mem_Ici.mpr (mem_Ioi.mp hv).le) (show w ∈ Ici (0:ℝ) from mem_Ici.mpr (mem_Ioi.mp hw).le)
      ha' hb' hab))
  simp only [smul_eq_mul] at hle ⊢
  linarith

end P21481

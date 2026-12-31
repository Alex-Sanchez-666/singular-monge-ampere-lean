import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gap_mesh_bound {X M J : ℝ → ℝ}
    (hbase : ∀ t > 0, X t ≤ t * M t)
    (hJ : ∀ t > 0, 0 ≤ J t)
    (hstep : ∀ s t, 0 < s → s < t →
      X t ≤ X s + (J t - J s) / 2 + (t-s)*(M t - M s))
    {v : ℝ} (hv : 0 < v) : X v ≤ J v / 2 := by
  have h (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
      X (((n:ℝ)+1)*δ) ≤ J (((n:ℝ)+1)*δ) / 2 + δ * M (((n:ℝ)+1)*δ) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul]
      linarith [hbase δ hd,hJ δ hd]
    | succ n ih =>
      rw [Nat.cast_succ]
      let s := ((n:ℝ)+1)*δ
      let t := ((n:ℝ)+1+1)*δ
      have he : t-s = δ := by unfold t s; ring
      have hi := hstep s t (by unfold s; positivity) (by linarith)
      rw [he] at hi
      change X s ≤ J s / 2 + δ * M s at ih
      change X t ≤ J t / 2 + δ * M t
      linarith
  have ht : Tendsto (fun n : ℕ => v / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) (a := (n:ℝ))) tendsto_natCast_atTop_atTop)
  have hl := (ht.mul_const (M v)).const_add (J v / 2)
  rw [zero_mul,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards with n
  have hi := h (v / ((n:ℝ)+1)) (by positivity) n
  rwa [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)] at hi

end P21481

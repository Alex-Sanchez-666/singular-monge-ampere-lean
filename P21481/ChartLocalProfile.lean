import P21481.ChartSmallBound
import P21481.ProjectedBallGain
import P21481.RoundGainPower
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

/-- Rescaling space by height divided by dual diameter works even in rank one. -/
theorem chart_local_profile (V : Submodule ℝ E) {k : ℕ} (hk : 0 < k)
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)} {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hr : ∀ v, (X v : Set E) = V.subtype '' closedBall 0 ((1/2)*v.val^((k:ℝ)+1)⁻¹))
    {t : ℕ → ℝ} (hp : ∀ n, PhysicalChart f (t n) (A n))
    (hA : Tendsto A atTop (𝓝 X)) :
    ∃ c > (0:ℝ), ∀ x : E, ‖x‖ ≤ 1/2 →
      Tendsto (fun n => f ((t n / diam (sectionAt univ f (t n))) • x) / t n)
        atTop (𝓝 (c * ‖V.starProjection x‖^(1+1/(k:ℝ)))) := by
  let b := fun n => t n / diam (sectionAt univ f (t n))
  have hd (n) := (hp n).2.2.1 _ (hp n).1
  have hb (n) : 0 < b n := div_pos (hp n).1 (hd n)
  have he (n) : diam (sectionAt univ f (t n)) * b n = t n :=
    mul_div_cancel₀ _ (hd n).ne'
  have bound (x : E) (hx : ‖x‖ ≤ 1) (n) : f (b n • x) / t n ∈ Icc (0:ℝ) 1 := by
    apply chart_small_bound hc hn hz (hp n).1
    rw [norm_smul,Real.norm_of_nonneg (hb n).le,← mul_assoc,he]
    exact mul_le_of_le_one_right (hp n).1.le hx
  obtain ⟨c,hc',law⟩ := round_gain_power hk 1
  refine ⟨c,hc' one_pos,?_⟩
  intro x hx
  have h2 : ‖(2:ℝ) • x‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨H,hH,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
    (fun i => bound x (by linarith) (ψ i))
  let σ := ψ ∘ φ
  have hscale : Tendsto (fun n => diam (sectionAt univ f (t (σ n))) * b (σ n) / t (σ n))
      atTop (𝓝 1) := by
    simp only [he,div_self (hp _).1.ne']
    exact tendsto_const_nhds
  have hl := chart_conjugate_limit hc hn hz (A:=A ∘ σ) (t:=t ∘ σ) (b:=b ∘ σ)
    (fun n => hp _) (hA.comp (hψ.comp hφ.tendsto_atTop)) (fun n => hb _) hscale (x:=x)
    (H:=H) ht ⟨1,by rintro _ ⟨n,rfl⟩; exact (bound _ h2 (σ n)).2⟩
  have hg (v : Ioi (0:ℝ)) := projected_ball_gain V
    (by have hv : 0 < v.val := v.property; positivity : 0 ≤ (1/2)*v.val^((k:ℝ)+1)⁻¹) (hr v) x
  simp_rw [hg] at hl
  have eq := law _ _ (norm_nonneg _) hH.1 hl
  rw [← eq]
  exact ⟨φ,ht⟩

end P21481

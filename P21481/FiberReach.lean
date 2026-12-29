import P21481.AxesSmall
import P21481.TranslatedSections
import P21481.FiberChord
import P21481.LongComponents
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

theorem short_fiber_reach (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (q : SectionBlowup u d) (hD : closedBall (0:E) q.R ⊆ D)
    {j : Fin d} (hj : q.k ≤ j.val) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, q.t n ≤ ε*(q.p n).l j ∧
      ∃ x ∈ shortSpace (q.p n).v q.k, M ≤ ‖x‖ ∧
        q.L n (q.a n + x) ∈ sectionAt (closedBall (0:E) q.R) u (ε*(q.p n).l j) := by
  let N := 2*M*(1+2*(d:ℝ))
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨c,δ,hδ,H⟩ := translated_sections ho hc hu hn hma q.radius hD (div_pos hN hε)
  have ht : Tendsto (fun n => ε*(q.p n).l j) atTop (𝓝 0) := by
    simpa using (blowup_axes_small ho hc hu hn hma q hD (fun _ => j)).const_mul ε
  filter_upwards [ht.eventually (gt_mem_nhds hδ),long_components_small q hj (ε • c),
    q.width ε⁻¹ (inv_pos.mpr hε)] with n hn' hlong hw
  let p := q.p n
  let y := (q.L n).symm (p.l j • (ε • c))
  let K := (q.L n) ⁻¹' sectionAt (closedBall (0:E) q.R) u (ε*p.l j)
  have hle : q.t n ≤ ε*p.l j := (inv_mul_le_iff₀ hε).mp (hw j)
  refine ⟨hle,?_⟩
  have hK : Convex ℝ K := (sectionAt_convex _ _ _).linear_preimage (q.L n).toLinearMap
  obtain ⟨z,hz,hf⟩ := long_correction p.v q.k y hlong
  have hi : closedBall (q.a n) 1 ⊆ K := fun _ hx => sectionAt_mono hle (q.innerBall n hx)
  have hsec := H (ε*p.l j) ⟨mul_pos hε (p.pos j),le_of_lt hn'⟩
  have hey : q.L n y = (ε*p.l j) • c := by
    unfold y
    rw [LinearEquiv.apply_symm_apply,smul_smul,mul_comm]
  have hy : y ∈ K := by
    rw [show K = (q.L n) ⁻¹' sectionAt (closedBall (0:E) q.R) u (ε*p.l j) from rfl,mem_preimage]
    rw [hey]
    simpa using hsec 0 (by simp; positivity)
  have hy' : y + N • p.v j ∈ K := by
    have h := hsec ((N/ε) • p.w j) (by
      rw [norm_smul,Real.norm_of_nonneg (div_pos hN hε).le,p.w.norm_eq_one,mul_one])
    rw [smul_add,smul_smul,show ε*p.l j*(N/ε) = N*p.l j by field_simp] at h
    unfold K
    rw [mem_preimage]
    rw [map_add,hey,map_smul,p.forward,smul_smul]
    exact h
  exact fiber_chord (shortSpace p.v q.k) hK (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d:ℝ))
    (q.center n) hz hi hy hy' hf ((shortSpace p.v q.k).smul_mem N (short_axis_mem p.v hj))
    (by rw [norm_smul,Real.norm_of_nonneg hN.le,p.v.norm_eq_one,mul_one])
end P21481

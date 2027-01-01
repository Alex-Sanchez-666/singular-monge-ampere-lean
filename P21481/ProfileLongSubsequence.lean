import P21481.CylinderLongProfiles
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

noncomputable def sphereMaximum (f : E → ℝ) (R : ℝ) : ℝ :=
  sSup (f '' sphere (0:E) R)

theorem profile_to_long_subsequence (V : Submodule ℝ E) (f : E → ℝ)
    {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 < a)
    (hg : ∀ᶠ R : ℝ in atTop, a * R^(1+1/(k:ℝ)) ≤ sphereMaximum f R ∧
      sphereMaximum f R ≤ b * R^(1+1/(k:ℝ)))
    (hp : TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x) / sphereMaximum f R)
      (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop)
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (ht' : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c > (0:ℝ), ∀ x ∈ V,
      Tendsto (fun i => f ((t (φ i))^((k:ℝ)/(k+1)) • x) / t (φ i))
        atTop (𝓝 (c * ‖x‖ ^ (1+1/(k:ℝ)))) := by
  let R := fun i => (t i)^((k:ℝ)/(k+1))
  let q := fun i => sphereMaximum f (R i)/t i
  have hR : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (k:ℝ)/(k+1))).comp ht'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.eventually hg)
  have hq (i : ℕ) (hi : N ≤ i) : q i ∈ Icc a b := by
    have he : (R i)^(1+1/(k:ℝ)) = t i := by
      unfold R
      rw [← Real.rpow_mul (ht i).le,
        show (k:ℝ)/(k+1)*(1+1/(k:ℝ)) = 1 by field_simp,Real.rpow_one]
    obtain ⟨hl,hu⟩ := hN i hi
    rw [he] at hl hu
    exact ⟨(le_div_iff₀ (ht i)).mpr hl,(div_le_iff₀ (ht i)).mpr hu⟩
  obtain ⟨c,hc,ψ,hψ,hl⟩ := isCompact_Icc.tendsto_subseq (fun i => hq (i+N) (by omega))
  let φ := fun i => ψ i+N
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hψ h) N
  refine ⟨φ,hφ,c,ha.trans_le hc.1,?_⟩
  intro x hx
  have h1 := hp.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have he : ‖V.orthogonalProjectionOnto x‖ = ‖x‖ :=
    congrArg norm (V.starProjection_eq_self_iff.mpr hx)
  rw [he] at h1
  have h2 : Tendsto (fun i => q (φ i)) atTop (𝓝 c) := hl
  refine (h2.mul (h1.comp (hR.comp hφ.tendsto_atTop))).congr (fun i => ?_)
  have hpos : 0 < q (φ i) := ha.trans_le (hq _ (by unfold φ; omega)).1
  have hm : 0 < sphereMaximum f (R (φ i)) := (div_pos_iff_of_pos_right (ht _)).mp hpos
  change sphereMaximum f (R (φ i))/t (φ i) *
    (f (R (φ i) • x) / sphereMaximum f (R (φ i))) = f (R (φ i) • x)/t (φ i)
  field_simp

end P21481

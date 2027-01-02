import P21481.DirMaximizer
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}

noncomputable def dirSupport (K : Set E) : E → ℝ := openConjugate K (fun _ => 0)

/-- The potential is defined by supporting planes on the primal set.
Only values on K are used. -/
noncomputable def dirPrimal (K : Set E) (h : E → ℝ) (x : E) : ℝ :=
  ⨆ y : E, ⟪x,y⟫ - dirSupport K y - h y

omit [FiniteDimensional ℝ E] in
theorem dir_support_ge (hk : IsCompact K) {x : E} (hx : x ∈ K) (y : E) :
    ⟪x,y⟫ ≤ dirSupport K y := by
  simpa [dirSupport] using open_conjugate_lower
    (dir_finite hk (continuousOn_const (c:=(0:ℝ)))) y hx

omit [FiniteDimensional ℝ E] in
theorem dir_plane_le (hk : IsCompact K) (hn : ∀ y, 0 ≤ h y)
    {x : E} (hx : x ∈ K) (y : E) :
    ⟪x,y⟫ - dirSupport K y - h y ≤ dirPrimal K h x := by
  unfold dirPrimal
  refine le_ciSup (f:=fun z : E => ⟪x,z⟫ - dirSupport K z - h z) ?_ y
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  exact sub_nonpos.mpr ((sub_nonpos.mpr (dir_support_ge hk hx z)).trans (hn z))

omit [FiniteDimensional ℝ E] in
theorem dir_primal_bounds (hk : IsCompact K) (hn : ∀ y, 0 ≤ h y)
    {x : E} (hx : x ∈ K) : -h 0 ≤ dirPrimal K h x ∧ dirPrimal K h x ≤ 0 := by
  have h0 : dirSupport K 0 = 0 := by
    have : Nonempty K := ⟨⟨x,hx⟩⟩
    simp [dirSupport,openConjugate]
  constructor
  · simpa [h0] using dir_plane_le hk hn hx 0
  apply ciSup_le
  intro z
  exact sub_nonpos.mpr ((sub_nonpos.mpr (dir_support_ge hk hx z)).trans (hn z))

omit [FiniteDimensional ℝ E] in
theorem dir_primal_convex (hk : IsCompact K) (hc : Convex ℝ K) (hn : ∀ y, 0 ≤ h y) :
    ConvexOn ℝ K (dirPrimal K h) := by
  refine ⟨hc,?_⟩
  intro x hx z hz a b ha hb hab
  apply ciSup_le
  intro y
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (dir_plane_le hk hn hx y) ha,
    mul_le_mul_of_nonneg_left (dir_plane_le hk hn hz y) hb,
    congrArg (fun t => t * (dirSupport K y + h y)) hab]
end P21481

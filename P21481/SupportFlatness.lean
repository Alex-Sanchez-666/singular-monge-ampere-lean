import P21481.FlatExponent
import P21481.FlatEscape
import P21481.FlatTubeVolume
import P21481.FlatSlopeMass
import P21481.FlatNormalDisk
import P21481.RangeDimension
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem support_flatness {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) :
    let m := gradient u 0
    let K := Submodule.span ℝ (outerNormals X m)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y ∈ X, ‖y-m‖ = r ∧
      ‖K.orthogonalProjectionOnto (y-m)‖ ≤ C * r ^ flatExponent d (Module.finrank ℝ K) := by
  intro m K
  let j := Module.finrank ℝ K
  have hdim : 2*j < d-1 := range_dimension hd he hc hlaw ho hX hfull hb rock
  have hj : 2*j < d := by omega
  obtain ⟨_,_,hm,h0,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  obtain ⟨z,a,ha,hz,hN⟩ := flat_normal_disk X m
  obtain ⟨R,hR,hR'⟩ := exists_between hz
  obtain ⟨c,hc',hlo⟩ := flat_slope_mass hc hlaw hX hfull hb
    (show 0 < R by linarith [norm_nonneg z]) hR'
  obtain ⟨A,hA,hbal⟩ := flat_balance hj ha hc'
  let α := (d:ℝ) / (d-2*j:ℕ)
  have hα : 0 < α := by
    have hk : 0 < d-2*j := by omega
    unfold α
    positivity
  have hV : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  refine ⟨A/a,div_pos hA ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,flat_power_small (A := A) hα (sub_pos.mpr hR)] with r hr hs
  change 0 < r at hr
  let s := A * r^α
  have hs' : 0 < s := by unfold s; positivity
  have ht := flat_tube_in_ball K ha hs' (show ‖z‖ + a + s < R by unfold s; linarith)
  have hv := hlo _ ht (contactTube_compact _ _ _ _).measurableSet
  have hl := flat_tube_volume μ (z := z) K ha hs'
  rw [he] at hl
  have hvol : μ.real (closedBall (0:E) (2*r)) * (s/a)^j <
      μ.real (slopeImage (ball 0 1) u (flatTube K z a s)) := by
    rw [μ.addHaar_real_closedBall 0 (by positivity),he]
    exact (hbal r hr _ hV).trans_le ((mul_le_mul_of_nonneg_left hl hc'.le).trans hv)
  have hout := fun x (hx : x ∈ ball (0:E) 1) y (hy : y ∈ slopes (ball 0 1) u x) (hn : y ∉ X) =>
    (boundary_output hc hlaw ho hX hfull hb rock h0 hx hy hn).1
  have hp : m ∈ slopes (ball 0 1) u 0 := by rw [h0]; exact mem_singleton _
  obtain ⟨y,hy,hr',hy'⟩ := flat_escape μ K ho hX hm hp ha hs' hr hN
    (ht.trans (ball_subset_ball hR'.le)) hout hvol
  refine ⟨y,hy,hr',?_⟩
  rw [flat_exponent_eq hj,Real.rpow_add_one hr.ne',div_mul_eq_mul_div,le_div_iff₀ ha]
  change a * _ ≤ A * r^α * r at hy'
  linarith
end P21481

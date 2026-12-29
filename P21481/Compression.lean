import P21481.ConeCompression
import P21481.ShearValue
import P21481.RankConvex
import P21481.StopCorrection
import P21481.EventualShear
import P21481.AxisCounts
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}
open scoped ENNReal

theorem compression_estimate (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d)
    (q : SectionBlowup u d) (hD : closedBall (0:E) q.R ⊆ D) :
    ∃ a > (0:ℝ), ∀ l : ℝ, 0 < l → l < 1 → a*l^(2*(d-q.k)) ≤ l^(d-1) := by
  have hmaCopy := hma
  obtain ⟨c,C,R,hc0,hcC,hR,_,H⟩ := hmaCopy
  let ρ := min R q.R
  have hr : 0 < ρ := lt_min hR q.radius
  let B := closedBall (0:E) q.R
  have hcomp (A : Set E) (hA : A ⊆ ball 0 ρ) (hm : MeasurableSet A) :
      ENNReal.ofReal c * singularRadialMeasure μ A ≤ μ (slopeImage B u A) ∧
      μ (slopeImage B u A) ≤ ENNReal.ofReal C * singularRadialMeasure μ A := by
    rw [show B = closedBall (0:E) q.R from rfl,
      slopeImage_closedBall_restrict hc hD (hA.trans (ball_subset_ball (min_le_right _ _)))]
    exact H A (hA.trans (ball_subset_ball (min_le_left _ _))) hm
  let b := 8*(d:ℝ)
  let M := 8*b
  let J := 8*b*M*d
  let η := min (1/2) J⁻¹
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hb : 3*(d:ℝ) < b := by unfold b; linarith
  have hb1 : 1 ≤ b := by linarith
  have hM : 3*(d:ℝ) < M := by unfold M; linarith
  have hbp : 0 < b := by linarith
  have hmp : 0 < M := by linarith
  have hj : 0 < J := by unfold J; positivity
  have he : 0 < η := lt_min (by norm_num) (inv_pos.mpr hj)
  have he' : η ≤ 1/2 := min_le_left _ _
  have hsmall : η*J ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (show η ≤ J⁻¹ from min_le_right _ _) hj.le).trans
    rw [inv_mul_cancel₀ hj.ne']
  have hC := hc0.trans_le hcC
  have hnB : ∀ x ∈ B, 0 ≤ u x := fun x hx => hn x (hD hx)
  let s := fun n => Classical.choice (fiber_stop_exists q hM hnB n)
  have hdom := stopping_domain ho hc hu hn hma q hD hmp s 1 hr
  refine ⟨c*(η^d)^2/(C*(2*η)^(d-1)),by positivity,?_⟩
  intro l hl hl'
  obtain ⟨n,hball,hsh⟩ := (hdom.and
    (eventually_contracting_shear q hd hbp hj.le he hl hl')).exists
  have ht := (q.heights n).1
  obtain ⟨T,_,hp,_⟩ := paired_coordinates (q.L n) ht one_pos
  have hball' := hball T hp
  rw [one_mul] at hball'
  let Q := T ⁻¹' B
  let U := fun x => u (T x)/q.t n
  have hsec (v : ℝ) : sectionAt Q U v = (q.L n) ⁻¹' sectionAt B u (q.t n*v) :=
    sectionAt_coord_change T (q.L n) ht hp B u v
  have h1 := hsec 1
  rw [mul_one] at h1
  have hi : closedBall (q.a n) 1 ⊆ sectionAt Q U 1 := by rw [h1]; exact q.innerBall n
  have hcont := (hc.continuousOn ho).mono hD
  have hex : Nonempty (ConeCorrection (q.p n).v q.k (s n).e b J
      {z | q.a n + z ∈ sectionAt Q U (s n).v}) := by
    rw [hsec]
    exact stop_correction q hmp (s n) hcont b
  obtain ⟨P⟩ := hex
  obtain ⟨S,hdet,hS,hctr⟩ := hsh T hp _ (s n).short (s n).unit _ P
  have hcoef : 2*η*l ≤ 1 := by nlinarith
  have hred (x : E) (hx : x ∈ closedCone b (s n).v (s n).e) : ‖T (S x)‖ ≤ ‖T x‖ :=
    (hctr x hx.1).trans (mul_le_of_le_one_left (norm_nonneg _) hcoef)
  obtain ⟨hA,hAS⟩ := cone_images T S hball' hred
  have hsub : ball (0:E) ρ ⊆ ball (0:E) q.R := ball_subset_ball (min_le_right _ _)
  have hQ : closedCone b (s n).v (s n).e ⊆ Q :=
    fun x hx => ball_subset_closedBall (hsub (hA ⟨x,hx,rfl⟩))
  have hSQ (x : E) (hx : x ∈ closedCone b (s n).v (s n).e) : S x ∈ interior Q :=
    rank_interior T (hsub (hAS ⟨_,⟨x,hx,rfl⟩,rfl⟩))
  have hcv : ConvexOn ℝ Q U := rank_convexOn T (hc.subset hD (convex_closedBall _ _)) ht
  have hT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hcon : ContinuousOn U Q :=
    (hcont.comp hT.continuousOn (fun _ h => h)).div_const _
  refine compression_from_cone μ hd hc0 hC hcomp he hl T (q.L n) S ht hp hdet
    (s n).unit (q.center n) hb hb1 hQ (fun x hx => interior_subset (hSQ x hx)) hA hAS
    (fun x hx => hctr x hx.1) hcv hcon (fun x hx => div_nonneg (hnB _ hx) ht.le) hi ?_ ?_ ?_
  · change sectionAt Q U 1 ⊆ _
    rw [h1]
    exact q.outerBall n
  · change _ ∈ sectionAt Q U (s n).v
    rw [hsec]
    exact (s n).contact
  intro x hx
  have hz : (0:E) ∈ Q := by
    change T 0 ∈ closedBall (0:E) q.R
    rw [map_zero]
    exact mem_closedBall_self q.radius.le
  exact shear_value hcv hz (by simp [U,hu]) hi P hb1 (s n).height he he' hsmall hl hl'
    S hS hx (hQ hx) (hSQ x hx)

/-- Lemma compression for the common blow-up sequence. -/
theorem compression (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d)
    (q : SectionBlowup u d) (hD : closedBall (0:E) q.R ⊆ D) :
    2*q.k ≤ d+1 := by
  obtain ⟨a,ha,h⟩ := compression_estimate ho hc hu hn hma hd q hD
  exact compression_count (NeZero.pos d) (Nat.add_sub_of_le q.rankLt.le) ha h
end P21481

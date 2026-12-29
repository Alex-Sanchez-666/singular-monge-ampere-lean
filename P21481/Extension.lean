import P21481.DualPairs
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

def extDomain (X : Set E) (u : E → ℝ) : Set E :=
  {x | BddAbove (range fun y : closure X => ⟪(y:E),x⟫ - dualBall u y)}

noncomputable def extQuantile (X : Set E) (u : E → ℝ) (x : E) : ℝ :=
  ⨆ y : closure X, ⟪(y:E),x⟫ - dualBall u y

omit [FiniteDimensional ℝ E] in
theorem ext_lower (hx : x ∈ extDomain X u) (hy : y ∈ closure X) :
    ⟪y,x⟫ - dualBall u y ≤ extQuantile X u x :=
  le_ciSup (show BddAbove (range fun z : closure X => ⟪(z:E),x⟫ - dualBall u z) from hx) ⟨y,hy⟩

omit [FiniteDimensional ℝ E] in
theorem ext_convex (u : E → ℝ) (hne : X.Nonempty) :
    ConvexOn ℝ (extDomain X u) (extQuantile X u) := by
  have H (x : E) (hx : x ∈ extDomain X u) (z : E) (hz : z ∈ extDomain X u)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (y : closure X) :
      ⟪(y:E),a • x+b • z⟫ - dualBall u y ≤
        a • extQuantile X u x + b • extQuantile X u z := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (ext_lower hx y.property) ha,
      mul_le_mul_of_nonneg_left (ext_lower hz y.property) hb,
      congrArg (fun r => r * dualBall u y) hab]
  constructor
  · intro x hx z hz a b ha hb hab
    refine ⟨a • extQuantile X u x + b • extQuantile X u z,?_⟩
    rintro _ ⟨y,rfl⟩
    exact H x hx z hz a b ha hb hab y
  intro x hx z hz a b ha hb hab
  let : Nonempty (closure X) := hne.closure.to_subtype
  exact ciSup_le (H x hx z hz a b ha hb hab)

theorem ball_in_ext (X : Set E) (hc : ConvexOn ℝ (ball (0:E) 1) u) :
    ball (0:E) 1 ⊆ extDomain X u := by
  intro x hx
  refine ⟨u x,?_⟩
  rintro _ ⟨y,rfl⟩
  have h : ⟪(y:E),x⟫ - u x ≤ dualBall u y := le_ciSup (dualBall_bddAbove hc y) ⟨x,hx⟩
  change ⟪(y:E),x⟫ - dualBall u y ≤ u x
  linarith

theorem ext_agrees (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hs : ∀ z ∈ ball (0:E) 1, slopes (ball 0 1) u z ⊆ closure X) :
    EqOn (extQuantile X u) u (ball 0 1) := by
  intro x hx
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_ball hc hx
  let : Nonempty (closure X) := ⟨⟨p,hs x hx hp⟩⟩
  apply le_antisymm
  · apply ciSup_le
    intro y
    have h : ⟪(y:E),x⟫ - u x ≤ dualBall u y := le_ciSup (dualBall_bddAbove hc y) ⟨x,hx⟩
    linarith
  have h := ext_lower (ball_in_ext X hc hx) (hs x hx hp)
  rw [dualBall_eq_of_slope hc hx hp] at h
  linarith
end P21481

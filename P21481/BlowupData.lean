import P21481.SectionSplit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Data on the common sequence used by compression and the long-axis argument.
The first k coordinates use zero-based indexing. -/
structure SectionBlowup (u : E → ℝ) (d : ℕ) [NeZero d] where
  R : ℝ
  radius : 0 < R
  δ : ℝ
  cutoff : 0 < δ
  t : ℕ → ℝ
  decreasing : StrictAnti t
  heights : ∀ n, t n ∈ Ioc 0 δ
  small : Tendsto t atTop (𝓝 0)
  divergence : Tendsto (fun n => t n /
    diam (sectionAt (closedBall (0:E) R) u (t n)) ^ (d+1)) atTop (𝓝 0)
  envelope : ∀ n, ∀ v ∈ Icc 1 (δ/t n),
    diam (sectionAt (closedBall (0:E) R) u (v*t n)) ≤
    v^(1/((d+1:ℕ):ℝ))*diam (sectionAt (closedBall (0:E) R) u (t n))
  L : ℕ → E ≃ₗ[ℝ] E
  p : ∀ n, PrincipalFrame (L n) d
  a : ℕ → E
  center : ∀ n, ‖a n‖ ≤ d
  innerBall : ∀ n, closedBall (a n) 1 ⊆ (L n) ⁻¹' sectionAt (closedBall (0:E) R) u (t n)
  outerBall : ∀ n, (L n) ⁻¹' sectionAt (closedBall (0:E) R) u (t n) ⊆ closedBall (a n) (d:ℝ)
  diamLower : ∀ n, 2*(p n).l 0 ≤ diam (sectionAt (closedBall (0:E) R) u (t n))
  diamUpper : ∀ n, diam (sectionAt (closedBall (0:E) R) u (t n)) ≤ 2*d*(p n).l 0
  width : ∀ W > (0:ℝ), ∀ᶠ n in atTop, ∀ i, W*t n ≤ (p n).l i
  k : ℕ
  rankPos : 0 < k
  rankLt : k < d
  ratio : Fin d → ℝ
  first : ratio 0 = 1
  sorted : Antitone ratio
  limits : ∀ i, Tendsto (fun n => (p n).l i / (p n).l 0) atTop (𝓝 (ratio i))
  long : ∀ i : Fin d, i.val < k → 0 < ratio i
  short : ∀ i : Fin d, k ≤ i.val → ratio i = 0
  gap : ∀ i j : Fin d, i.val < k → k ≤ j.val →
    Tendsto (fun n => (p n).l j / (p n).l i) atTop (𝓝 0)
end P21481

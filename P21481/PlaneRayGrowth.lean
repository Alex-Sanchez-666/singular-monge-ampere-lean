import P21481.PlaneRaySecants
import P21481.PlaneRayInverse
import P21481.PlaneRayScale
open Filter Topology
namespace P21481

def PlaneRayGrowth (q : ℝ → ℝ) : Prop :=
  Tendsto q atTop atTop ∧
  (∀ᶠ P in atTop, ∀ p, q p ≤ 8*q P*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) ∧
  Tendsto (fun p => Real.log (q p)/Real.log p) atTop (𝓝 1)

theorem plane_ray_bounds {g X M q : ℝ → ℝ} (hs : ∀ x y, g x + X x*(y-x) ≤ g y)
    (hz : g 0 = 0) (hm : ∀ᶠ r in atTop, 0 < M r)
    (hg : ∀ a : ℝ, Tendsto (fun r => g (a*r)/M r) atTop (𝓝 (a^2)))
    (hi : ∀ p, X (q p) = p) (hq : Monotone q) :
    Tendsto q atTop atTop ∧
    (∀ᶠ P in atTop, ∀ p, q p ≤ 8*q P*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) ∧
    ∀ᶠ p in atTop, M (q p) ≤ 2*(p*q p) ∧ p*q p ≤ 3*M (q p) := by
  obtain ⟨ht,hu⟩ := plane_ray_inverse hs hi
  have h := ht.eventually (plane_ray_secants hs hz hm hg)
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  refine ⟨ht,?_,?_⟩
  · filter_upwards [eventually_ge_atTop b,eventually_gt_atTop 0,
      ht.eventually (eventually_ge_atTop 0)] with P hP hp h0
    apply plane_ray_scale hq hp h0
    intro x hx
    apply hu
    simpa only [hi] using (hb x (hP.trans hx)).2.2
  filter_upwards [h] with p h1
  simpa only [hi] using And.intro h1.1 h1.2.1
end P21481

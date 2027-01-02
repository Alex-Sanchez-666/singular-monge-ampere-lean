# Reading the ray example

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Complete Lean statement](P21481/RayRealization.lean#L17) · [Overview](README.md) · [What changes outside the ball?](REVIEW.md#continuation-of-the-potential)

The proposition in `ray.tex` gives a bounded strictly convex support whose median lies on its boundary. It realizes a one-dimensional cone of missing ranks in every dimension $d\ge4$.

Choose a vertical unit vector $e$ and put $b=\langle e,y\rangle$. In Lean, $a=d-3>0$, so $a+2=d-1$. Writing $y=z+be$ with $z\perp e$ gives $A=\lVert y\rVert^2$. The [potential](P21481/RayPotential.lean#L12) is therefore $H=A^{a+2}b^{-a}$ on $b>0$.

| Assertion | How it appears in Lean |
|---|---|
| The support is cut out by the gradient norm. | [rayH_deriv and rayF_deriv](P21481/RayJacobian.lean#L14) identify the gradient and its derivative. [rayDomain](P21481/RayDomain.lean#L8) requires $b>0$ and $\lVert\nabla H\rVert<1$. |
| The density has the stated determinant factor. | [inverseDensity](P21481/RadialImageChange.lean#L13) uses the absolute determinant and $c_d=(d\,\mu(B))^{-1}$. [ray_density_formula](P21481/RayDensity.lean#L14) removes the absolute value by positivity using [rayJ_det](P21481/RayDeterminant.lean#L27). |
| The density is smooth and uniformly bounded above and below by positive constants. | [Smoothness](P21481/RayDensitySmooth.lean) and [bounds](P21481/RayDensityBounds.lean) hold on the whole positive half-space. |
| The support is open, bounded and strictly convex. | [ray_realization](P21481/RayRealization.lean#L17) includes strict convexity of its closure. [rayDomain_frontier](P21481/RayFrontier.lean) places zero on the boundary. |
| The law is a probability and the median is zero. | Unfold [RealizedTransport](P21481/InverseConstruction.lean#L18). The density is restricted to the support by its indicator. The statement includes both the singleton slope at zero and the value of the gradient. |
| The image of the distribution map omits exactly the downward ray in the open ball. | The last equality of [ray_realization](P21481/RayRealization.lean#L17) uses [missingRay](P21481/RayDirection.lean#L9), the set of multiples $te$ for $t\le0$. |

The construction supplies its own potential and pushforward. It needs no assumption that a transport exists for an arbitrary prescribed law.

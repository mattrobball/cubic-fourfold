module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The natural biholomorphism from a smooth universal cubic fiber to its projective zero set

For a nonzero cubic form `F` with smooth hypersurface `H_F = Proj (ℂ[x₀, …, x₅] / (F))`, let
`b : Spec ℂ ⟶ ℙV` be the `ℂ`-point of the projective space of cubic forms represented by the
line `ℂ F`, and `X_b = U ×_{ℙV, b} Spec ℂ` the scheme-theoretic fiber of the universal cubic
hypersurface (the fiber of `def.cubic_fourfold.fiber_identification`, written here as
`Over.mk (pullback.snd π b)`). `X_b` is smooth of relative dimension `4`, so its complex points
carry HodgeConjecture's complex-analytic manifold structure (`AlgebraicGeometry.ComplexPoint`,
with charts from algebraic étale coordinates); this is `X_b^an`.

The natural map `X_b^an → T_F = {p ∈ ℙ⁵(ℂ) : F(p) = 0}` is induced by the ambient projection
`U ⟶ ℙ⁵_ℂ`: a complex point of `X_b` goes to the line whose vanishing ideal is the homogeneous
prime of its image in `ℙ⁵_ℂ`. Since `φ_F : X_b ≅ H_F` followed by the embedding `H_F ⟶ ℙ⁵_ℂ` is
this projection, it is the map induced by `φ_F` and the projective embedding, and it commutes
with the embeddings into `ℙ⁵(ℂ)`. Holomorphy is stated through the standard affine coordinates
`v ↦ (vᵢ / vⱼ)ᵢ` of `ℙ⁵(ℂ)`, since `T_F` (an embedded complex submanifold of `ℙ⁵(ℂ)` for its
analytic cubic charts) has no manifold instance: the map is continuous and its affine
coordinates are analytic, and its inverse is continuous and, inside the chart of `X_b^an` at each
image point, locally an analytic function of the affine coordinates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HodgeAtoms




/-- The affine coordinates `(vᵢ / vⱼ)ᵢ` of a point `[v]` of `ℙ⁵(ℂ)` in the standard chart
`vⱼ ≠ 0`; they do not depend on the representative `v`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.affine_coordinates"]
def projectiveAffineCoords (p : Projectivization ℂ (Fin 6 → ℂ)) (j : Fin 6) : Fin 6 → ℂ :=
  fun i => p.rep i / p.rep j

/-- For a point `p` of complex projective 5-space `ℙ⁵(ℂ)` (the projectivization over `ℂ` of
`Fin 6 → ℂ`) and `i`, `j` ranging over `Fin 6`, its six homogeneous coordinates, the `i`-th
affine coordinate of `p` in the `j`-th patch is the ratio of homogeneous coordinates
`p.rep i / p.rep j`. -/
theorem projectiveAffineCoords_apply (p : Projectivization ℂ (Fin 6 → ℂ)) (j i : Fin 6) :
    projectiveAffineCoords p j i = p.rep i / p.rep j := rfl







end HodgeAtoms

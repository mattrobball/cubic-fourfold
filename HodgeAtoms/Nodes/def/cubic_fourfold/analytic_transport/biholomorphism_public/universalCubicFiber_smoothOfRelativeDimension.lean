module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four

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







/-- The universal fiber at the `ℂ`-point `[F]` of a nonzero cubic form with smooth hypersurface
is smooth of relative dimension `4` over `ℂ`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.relative_dimension_four"]
theorem universalCubicFiber_smoothOfRelativeDimension (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b) :
    SmoothOfRelativeDimension 4 (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)).hom := by
  let e := («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb).1
  have : SmoothOfRelativeDimension 4
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have : IsIso e.hom.left := inferInstance
  have : SmoothOfRelativeDimension 0 e.hom.left := inferInstance
  have hcomp : SmoothOfRelativeDimension 4
      (e.hom.left ≫ («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 4)
      (e.hom.left ≫ («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom))
  rw [Over.w e.hom] at hcomp
  exact hcomp







end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.LinearAlgebra.Projectivization.AffineChart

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

/-- The ambient projection `U ⟶ ℙ⁵_ℂ` of the universal cubic hypersurface
`U ⊆ ℙV ×_ℂ ℙ⁵_ℂ`: the closed immersion of `U` followed by the second projection. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.ambient_projection"]
def universalAmbientProjection :
    letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := MvPolynomial.gradedAlgebra
    «def.parameter_space_of_cubics.universal_hypersurface».left ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := by
  unfold «def.parameter_space_of_cubics.universal_hypersurface»
  exact Scheme.IdealSheafData.subschemeι _ ≫ pullback.snd _ _


/-- A map `g` from the complex points of the fiber `X_b = U ×_{ℙV, b} Spec ℂ` to `ℙ⁵(ℂ)` is the
ambient comparison: for every complex point `x`, the homogeneous prime of the image of `x` under
the ambient projection `X_b ⟶ U ⟶ ℙ⁵_ℂ` consists exactly of the forms vanishing at a
representative of `g x`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.ambient_comparison", no_expose]
def IsAmbientComparison
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (g : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) →
        Projectivization ℂ (Fin 6 → ℂ)) : Prop :=
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := MvPolynomial.gradedAlgebra
  ∀ (x : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)))
    (v : Fin 6 → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = g x →
      ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
        (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
        f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
            (x.left ≫ pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
              universalAmbientProjection).base (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
          MvPolynomial.eval v f = 0











end HodgeAtoms

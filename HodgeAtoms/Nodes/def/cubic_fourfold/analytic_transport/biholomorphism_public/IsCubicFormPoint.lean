module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.Data.Finsupp.Weight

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


/-- `b : Spec ℂ ⟶ ℙV` is the `ℂ`-point represented by the line `ℂ F`: it is a section of
`ℙV ⟶ Spec ℂ` and the homogeneous prime of its image is the ideal of forms on `V = R₃` that
vanish at `F`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.form_point"]
def IsCubicFormPoint (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left) :
    Prop :=
  let Vdual := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  b ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _ ∧
    ∀ (d : ℕ) (s : SymmetricAlgebra ℂ Vdual) (_ : s ∈ 𝒜 d),
      s ∈ (show ProjectiveSpectrum 𝒜 from
          b.base (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
        SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ⟨F, hhom⟩) s = 0












end HodgeAtoms

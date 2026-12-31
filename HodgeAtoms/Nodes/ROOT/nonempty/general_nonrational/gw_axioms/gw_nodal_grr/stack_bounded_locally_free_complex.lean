module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.GrothendieckAbelian

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A bounded complex of Cartesian finite locally free modules. The complex on the
small étale site has precisely the induced differentials, in the displayed termwise
identifications. The two presentations allow the same representative to be used for
Chern operations and in the derived category. -/
@[blueprint "stack_bounded_locally_free_complex"]
structure StackBoundedLocallyFreeComplex (X : StackInGroupoids.{u}) where
  lower : ℤ
  upper : ℤ
  complex : CochainComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))) ℤ
  ge : complex.IsStrictlyGE lower
  le : complex.IsStrictlyLE upper
  term : ℤ → StackFiniteLocallyFreeModule X
  termIso : ∀ i, (term i).carrier ≅ complex.X i
  etale : CochainComplex (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) ℤ
  etaleIso : ∀ i, stackFiniteLocallyFree_toEtale (term i) ≅ etale.X i
  differential : ∀ i j,
    (etaleIso i).hom ≫ etale.d i j =
      stackFiniteLocallyFree_toEtaleMap (M₀ := term i) (M₁ := term j)
        ((termIso i).hom ≫ complex.d i j ≫ (termIso j).inv) ≫ (etaleIso j).hom

end HodgeAtoms.Stack

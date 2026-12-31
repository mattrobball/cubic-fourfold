module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- The pullback transition isomorphism for the trivial rank-one finite locally free sheaf along a
scheme morphism. -/
def finiteLocallyFree_trivialPullbackIso {T' T : Scheme.{u}} (f : T' ⟶ T) :
    (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)) ≅
      (InvertibleSheaf.toFiniteLocallyFree T').obj (InvertibleSheaf.trivial T') :=
  ObjectProperty.isoMk _
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _) ≪≫
      InvertibleSheaf.pullbackTrivialObjIso f)



















end HodgeAtoms.Stack

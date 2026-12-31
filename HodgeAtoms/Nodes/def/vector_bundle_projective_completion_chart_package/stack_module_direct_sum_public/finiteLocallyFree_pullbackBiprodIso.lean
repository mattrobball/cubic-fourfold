module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackPreservesBinaryBiproducts
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}







/-- The canonical isomorphism `f^* (M ⊞ N) ≅ f^* M ⊞ f^* N` for finite locally free sheaves. -/
def finiteLocallyFree_pullbackBiprodIso {T' T : Scheme.{u}} (f : T' ⟶ T)
    (M N : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullback f).obj (M ⊞ N) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj M ⊞ (FiniteLocallyFreeSheaf.pullback f).obj N :=
  (FiniteLocallyFreeSheaf.pullback f).mapBiprod M N













end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackAdditive

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}






/-- Pullback of finite locally free sheaves preserves binary biproducts. -/
instance finiteLocallyFree_pullbackPreservesBinaryBiproducts {T' T : Scheme.{u}} (f : T' ⟶ T) :
    PreservesBinaryBiproducts (FiniteLocallyFreeSheaf.pullback f) :=
  preservesBinaryBiproducts_of_preservesBiproducts _














end HodgeAtoms.Stack

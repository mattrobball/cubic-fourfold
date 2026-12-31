module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso_api2.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}















/-- The first projection `(M ⊕ N).carrier ⟶ M.carrier` on the big fppf site of `Z`. -/
def stackFiniteLocallyFree_biprod_fst (M N : StackFiniteLocallyFreeModule Z) :
    (stackFiniteLocallyFree_biprod M N).carrier ⟶ M.carrier where
  val :=
    { app := fun y =>
        ((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop).hom.val.app
          (op ⊤)) ≫
        ((Scheme.Modules.pullbackId y.unop.base).inv.app (M.pullback y.unop).obj).val.app (op ⊤) ≫
        (M.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))
      naturality := fun {_ _} f => stackFiniteLocallyFree_biprod_fst_naturality M N f }





end HodgeAtoms.Stack

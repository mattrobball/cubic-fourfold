module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- The first projection on sections is the scheme first projection on global sections
transported through the comparison with the big site. -/
theorem stackFiniteLocallyFree_biprod_fst_app (M N : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    (stackFiniteLocallyFree_biprod_fst M N).val.app y =
      ((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop).hom.val.app
        (op ⊤)) ≫
      ((Scheme.Modules.pullbackId y.unop.base).inv.app (M.pullback y.unop).obj).val.app (op ⊤) ≫
      (M.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop))) := by
  rfl

end HodgeAtoms.Stack

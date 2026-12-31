module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso_api2.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

















/-- The second projection `(M ⊕ N).carrier ⟶ N.carrier` on the big fppf site of `Z`. -/
def stackFiniteLocallyFree_biprod_snd (M N : StackFiniteLocallyFreeModule Z) :
    (stackFiniteLocallyFree_biprod M N).carrier ⟶ N.carrier where
  val :=
    { app := fun y =>
        ((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop).hom.val.app
          (op ⊤)) ≫
        ((Scheme.Modules.pullbackId y.unop.base).inv.app (N.pullback y.unop).obj).val.app (op ⊤) ≫
        (N.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))
      naturality := fun {_ _} f => stackFiniteLocallyFree_biprod_snd_naturality M N f }



/-- The second projection on sections is the scheme second projection on global sections
transported through the comparison with the big site. -/
theorem stackFiniteLocallyFree_biprod_snd_app (M N : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    (stackFiniteLocallyFree_biprod_snd M N).val.app y =
      ((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop).hom.val.app
        (op ⊤)) ≫
      ((Scheme.Modules.pullbackId y.unop.base).inv.app (N.pullback y.unop).obj).val.app (op ⊤) ≫
      (N.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop))) := by
  rfl

end HodgeAtoms.Stack

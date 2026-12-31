module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory

/-- The strict fibre object pulled back along `ψ` is the pullback of the strict fibre
object: `mk (ψ ≫ g) (pullback of ξ along ψ)` is isomorphic to the pullback along `ψ` of
`mk g ξ` in the strict fibre over the source of `ψ`. This is `isoP` at the explicit
slice morphism `Over.homMk ψ`. -/
def sliceExtension_mk_pull_iso {S T b : Scheme.{0}}
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) (g : T ⟶ S) (ψ : b ⟶ T)
    (ξ : P.obj ⟨op (Over.mk g)⟩) :
    HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk (ψ ≫ g)
        ((P.map (Over.homMk ψ rfl).op.toLoc).toFunctor.obj ξ) ≅
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.pull (F := P) ψ).obj
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk g ξ) :=
  isoP (show Over.mk (ψ ≫ g) ⟶ Over.mk g from Over.homMk ψ rfl) ξ

end HodgeAtoms.Stack

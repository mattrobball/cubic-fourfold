module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.sliceExtension_isPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice

/-! # A stack born over a scheme `S` as a stack over `S`

A pseudofunctor `F` on the slice `Sch/S` with groupoid fibres that is an fppf stack gives, through
its slice extension, a stack over `S` in the bundled sense: the stack is the slice extension of `F`
and the structure morphism to `h_S` sends an object `(g, x)` over `T` to `g : T ⟶ S`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe v u

attribute [local instance] CategoryTheory.uliftCategory


/-- A stack born over a scheme `S`, i.e. a pseudofunctor `F` on the slice `Sch/S` whose fibres are
groupoids and which is a stack for the fppf topology on `Sch/S`, as a stack over `S`: the stack is
the slice extension of `F` (fibre over `T`: pairs `(g : T ⟶ S, x ∈ F(T, g))`), and the structure
morphism to `h_S` sends `(g, x)` to `g`. -/
@[blueprint "def.stack_layer.stack_over.of_slice"]
def StackOver.ofSlice {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S)) : StackOver S where
  X :=
    { toSchPseudofunctor := sliceExtension F
      isGroupoid := private sliceExtension_isGroupoid hG
      isStack :=
        { toIsPrestack := sliceExtension_isPrestack F _ hS.toIsPrestack
          essSurj_of_sieve := fun R hR => sliceExtension_effectiveDescent F _ hS R hR } }
  toBase := sliceToBase F

end HodgeAtoms.Stack

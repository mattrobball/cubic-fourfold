module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_separated
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# 2-fibre products of separated Deligne–Mumford stacks
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For separated Deligne–Mumford stacks `X`, `Y`, `Y'` of finite type over a scheme `B` and
morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y` over `B`, the 2-fibre product `X ×_Y Y'` is a separated
(over `B`) Deligne–Mumford stack. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack"]
theorem product_separated_dm_stack {B : Scheme.{u}} {X Y Y' : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (hXft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hYft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY'ft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hXsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hYsep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hY'sep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    (hXdm : dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X)
    (hYdm : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y.X)
    (hY'dm : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y'.X) :
    dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct f g) ∧
      dmFiniteTypeProperStacks.IsDeligneMumfordStack (StackOver.twoFibreProduct f g).X := by
  have hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack
      (StackOver.twoFibreProduct f g).X :=
    product_separated_dm_stack_dm f g hXdm hYdm hY'dm
  have hAlg : IsAlgebraicStack (StackOver.twoFibreProduct f g).X :=
    hDM.isAlgebraicStack
  have hDiag :
      ∀ (T : Scheme.{u})
        (a b : StackInGroupoids.Hom (schemeStack T)
          (StackOver.twoFibreProduct f g).X),
        (StackOver.twoFibreProduct f g).str
            ((a.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
          (StackOver.twoFibreProduct f g).str
            ((b.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
        ∀ R : SpaceRep a b, IsProperHom R.isomToBase :=
    product_separated_dm_stack_separated f g hXsep hYsep hY'sep
  exact ⟨⟨hAlg, hDiag⟩, hDM⟩

end HodgeAtoms.Stack

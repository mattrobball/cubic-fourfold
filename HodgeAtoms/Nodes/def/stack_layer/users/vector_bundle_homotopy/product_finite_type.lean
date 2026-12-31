module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# 2-fibre products of finite-type stacks are of finite type
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For separated Deligne–Mumford stacks `X`, `Y`, `Y'` of finite type over a scheme `B` and
morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y` over `B`, the 2-fibre product `X ×_Y Y'` is of finite type
over `B`. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.product_finite_type"]
theorem twoFibreProduct_finiteType {B : Scheme.{u}} {X Y Y' : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (hXdm : dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X)
    (hYdm : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y.X)
    (hY'dm : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y'.X)
    (hXsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hYsep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hY'sep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    (hXft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hYft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY'ft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y') :
    dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct f g) := by
  have hXalg : IsAlgebraicStack X.X := hXft.1
  have hYalg : IsAlgebraicStack Y.X := hYft.1
  have hY'alg : IsAlgebraicStack Y'.X := hY'ft.1
  refine ⟨twoFibreProduct_isAlgebraicStack f.left g.left hXalg hYalg hY'alg, ?_⟩
  exact twoFibreProduct_existsFiniteAtlas f g hYdm hYsep hXft hY'ft

end HodgeAtoms.Stack

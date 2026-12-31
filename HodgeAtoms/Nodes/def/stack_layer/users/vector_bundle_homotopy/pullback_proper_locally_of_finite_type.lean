module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

/-!
# Local finite type under base change of proper morphisms

Second condition of the base-change stability of proper morphisms of Deligne–Mumford stacks:
after any base change `t' : h_T ⟶ Y'`, every smooth atlas over the base-changed stack composes
with the second projection to a map `U ⟶ T` locally of finite type. This is the second of four
children of `def.stack_layer.users.vector_bundle_homotopy.pullback_proper`.
-/

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `X`, `Y`, `Y'` be Deligne–Mumford stacks, separated and of finite type over `B`, let
`p : X ⟶ Y` be proper and `g : Y' ⟶ Y` a morphism over `B`. Then for every scheme `T` and
`t' : h_T ⟶ Y'`, and every smooth atlas over the base change `X ×_Y Y' ×_{Y'} h_T`, the
composite `U ⟶ T` to `T` is locally of finite type. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.pullback_proper_locally_of_finite_type"]
theorem pullback_proper_locally_of_finite_type {B : Scheme.{u}} {X Y Y' : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hp : IsProperMorphismDMStacks hX hY p) :
    ∀ (T : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T) Y'.X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left t')),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd p g).left t')))) := by
  have _ := hp
  have hX'ft := twoFibreProduct_finiteType p g hX.1 hY.1 hY'.1
    hX.2.1 hY.2.1 hY'.2.1 hX.2.2 hY.2.2 hY'.2.2
  rcases hX'ft with ⟨hX'alg, ⟨A₀, _, hA₀lft⟩⟩
  have hX'lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (StackOver.twoFibreProduct p g) := ⟨hX'alg, A₀, hA₀lft⟩
  intro T t' A
  let p' : StackOver.Hom (StackOver.twoFibreProduct p g) Y' :=
    StackOver.twoFibreProductSnd p g
  let Z : StackOver T := ⟨twoFibreProductStack p'.left t',
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p'.left t'⟩
  have hZ : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Z := by
    simpa [Z] using stackBaseChange_locallyOfFiniteType p' hX'lft hY'.2.2.1 t'
  have hAll : ∀ A' : SmoothAtlas Z.X.toSchPseudofunctor,
      LocallyOfFiniteType (Z.atlasStr A') :=
    (finite_type_atlas_criterion Z hZ.1).1.mpr hZ
  have hEq : yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p'.left t'))) = Z.atlasStr A := by
    let φ := homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p'.left t'))
    have hmap : (yoneda.map (yoneda.preimage φ)).app (op A.U) (𝟙 A.U) = φ.app (op A.U) (𝟙 A.U) :=
      congrFun (congrArg (fun η => (η.app (op A.U) : _ → _)) (yoneda.map_preimage φ)) (𝟙 A.U)
    have hlhs : ∀ f : A.U ⟶ T, (yoneda.map f).app (op A.U) (𝟙 A.U) = f := fun f => by
      simp
    rw [← hlhs (yoneda.preimage φ), hmap]
    rfl
  rw [hEq]
  exact hAll A

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialGroupPresheafSliceAction
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialGroupPresheafSliceAction

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false






/-- For the trivial slice action, the action morphism of `trivialDmStackGroupAction` equals the
second projection `T ×_S Y ⟶ Y`. -/
theorem trivialDmStackGroupAction_smul_eq_proj {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    (trivialDmStackGroupAction T Y).smul =
      groupSchemeActionProjectionPseudofunctor T.X
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) := by
  let M := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let act : StrictSliceGroupAction T Y.val :=
    trivialGroupPresheafSliceAction (yonedaGrp.obj T) Y.val
  have happ : ∀ V, ((trivialDmStackGroupAction T Y).smul).app V =
      (groupSchemeActionProjectionPseudofunctor T.X M).app V := by
    intro V
    apply Cat.Hom.ext
    apply CategoryTheory.Functor.hext
    · intro x
      rfl
    · intro x y f
      apply heq_of_eq
      apply Subtype.ext
      apply Pseudofunctor.CoGrothendieck.Hom.ext
      · rfl
      · simp [trivialDmStackGroupAction, sliceExtensionDmStackGroupAction,
          sliceExtensionActionMorphism, sliceExtensionActionApp,
          GroupPresheafSliceAction.fiberMap, GroupPresheafSliceAction.totalMap,
          trivialGroupPresheafSliceAction, groupSchemeActionProjectionPseudofunctor,
          TauCeti.Stack.twoFiberProduct.snd]
  let toOn (X : StackInGroupoids.{u}) :
      StackInGroupoidsOn.{u + 1, u, u, u + 1} Scheme.fppfTopology :=
    ⟨X.toSchPseudofunctor, fun U => X.isGroupoid U.unop, X.isStack⟩
  let mkOn {X Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Z) :
      toOn X ⟶ toOn Z :=
    Bicategory.InducedBicategory.mkHom φ
  have h1 : StackMorphismHasTransportNaturality (mkOn (trivialDmStackGroupAction T Y).smul) := by
    intro V W v x
    let x' := ((groupSchemeActionProduct T.X M).X.toSchPseudofunctor.map v).toFunctor.obj x
    exact ⟨(act.fiber_pull_obj_of_eq v.as.unop x.snd
      (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase v.as x)
      (sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V.as.unop x)
      (sliceExtensionActionGroupPoint Y.property.1 Y.property.2 W.as.unop x')
      (sliceExtensionActionGroupPoint_pull_heq Y.property.1 Y.property.2 v x)).symm, rfl⟩
  have h2 : StackMorphismHasTransportNaturality
      (mkOn (show StackInGroupoids.Hom (groupSchemeActionProduct T.X M).X M.X from
        groupSchemeActionProjectionPseudofunctor T.X M)) := by
    intro V W v x
    exact ⟨rfl, by simp [mkOn, groupSchemeActionProjectionPseudofunctor, TauCeti.Stack.twoFiberProduct.snd]; rfl⟩
  exact congrArg Bicategory.InducedBicategory.Hom.hom
    (cat_strongTrans_eq_of_transport (α := mkOn (trivialDmStackGroupAction T Y).smul)
      (β := mkOn (show StackInGroupoids.Hom (groupSchemeActionProduct T.X M).X M.X from
        groupSchemeActionProjectionPseudofunctor T.X M))
      happ h1 h2)

end HodgeAtoms

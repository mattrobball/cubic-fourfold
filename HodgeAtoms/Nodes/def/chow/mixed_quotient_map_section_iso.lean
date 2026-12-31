module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))

/-- The mixed map of the identity equivariant map is a fibrewise equivalence. -/
private theorem isFiberwiseEquiv_mixedQuotientMap_id (X : AffineEquivariantDMStack k r)
    {C : StackOver (Spec (CommRingCat.of k))} (c : StackOver.Hom C BT) :
    (stackActionMixedQuotientMapAlong Tgrp X.stack X.action c X.stack X.action
      (𝟙 X.action.action)).left.IsFiberwiseEquiv := by
  have hq : (stackActionQuotientMap Tgrp X.stack X.stack X.action X.action
      (𝟙 X.action.action)).left.IsFiberwiseEquiv := by
    obtain ⟨θ⟩ := stackActionQuotientMap_id_iso Tgrp X.stack X.action
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact Functor.isEquivalence_of_iso (F := 𝟭 _)
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ.symm ⟨op T⟩))
  have hsq := stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp X.stack X.action c
    X.stack X.action (𝟙 X.action.action)
  obtain ⟨cl, hlift⟩ := hsq.exists_lift_isEquivalence
  have hfst := StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_fst
    (X := (StackOver.twoFibreProduct (stackActionQuotientForget Tgrp X.stack X.action) c).X)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (stackActionQuotientForget Tgrp X.stack X.action).left c.left)
    (stackActionQuotientMap Tgrp X.stack X.stack X.action X.action (𝟙 X.action.action)).left hq
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  have h1 := hlift (op T)
  have h2 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hfst T
  refine @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ cl) ⟨op T⟩)) ?_
  change (_ ⋙ _).IsEquivalence
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2

/-- If `f` followed by `g` is isomorphic to the identity equivariant map of `X`, then the
mixed map of `f` followed by the mixed map of `g` is isomorphic to the identity of the mixed
space of `X`. -/
theorem mixedQuotientMap_comp_id_iso
    (X Y : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Y.action.action) (g : Y.action.action ⟶ X.action.action)
    (cell : f ≫ g ≅ 𝟙 X.action.action)
    {C : StackOver (Spec (CommRingCat.of k))} (c : StackOver.Hom C BT) :
    let MX := StackOver.twoFibreProduct (stackActionQuotientForget Tgrp X.stack X.action) c
    let MY := StackOver.twoFibreProduct (stackActionQuotientForget Tgrp Y.stack Y.action) c
    Nonempty
      (((show MX.X.toSchPseudofunctor ⟶ MY.X.toSchPseudofunctor from
            (stackActionMixedQuotientMapAlong Tgrp X.stack X.action c
              Y.stack Y.action f).left) ≫
          (show MY.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor from
            (stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action c
              X.stack X.action g).left)) ≅
        𝟙 MX.X.toSchPseudofunctor) := by
  intro MX MY
  let m1 : StackOver.Hom MX MX :=
    stackActionMixedQuotientMapAlong Tgrp X.stack X.action c X.stack X.action
      (𝟙 X.action.action)
  obtain ⟨α⟩ := mixedQuotientMapComposition X Y X f g (𝟙 _) cell c
  obtain ⟨β⟩ := mixedQuotientMapComposition X X X (𝟙 _) (𝟙 _) (𝟙 _)
    (Bicategory.leftUnitor (𝟙 X.action.action)) c
  obtain ⟨e', -, ⟨γ₀⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv m1
    (isFiberwiseEquiv_mixedQuotientMap_id X c)
  let a : MX.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor := m1.left
  let b : MX.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor := e'.left
  have β' : a ≫ a ≅ a := β
  have γ' : b ≫ a ≅ 𝟙 _ := γ₀
  have h : a ≅ 𝟙 _ :=
    (Bicategory.leftUnitor a).symm ≪≫ Bicategory.whiskerRightIso γ'.symm a ≪≫
      Bicategory.associator b a a ≪≫ Bicategory.whiskerLeftIso b β' ≪≫ γ'
  exact ⟨α ≪≫ h⟩

end HodgeAtoms.Stack

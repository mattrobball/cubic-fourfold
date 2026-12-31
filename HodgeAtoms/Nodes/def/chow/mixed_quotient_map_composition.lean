module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.comp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.forgetComparisonComp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.comp_triangle.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Mixed-space maps of an equivariant triangle that commutes up to a specified invertible
modification compose up to an invertible 2-cell. -/
@[blueprint "mixed_quotient_map_composition"]
theorem mixedQuotientMapComposition
    (X Y Z : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Y.action.action) (g : Y.action.action ⟶ Z.action.action)
    (h : X.action.action ⟶ Z.action.action) (cell : f ≫ g ≅ h)
    {C : StackOver (Spec (CommRingCat.of k))}
    (c : StackOver.Hom C
      (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
        (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :
    let MX := StackOver.twoFibreProduct
      (stackActionQuotientForget Tgrp X.stack X.action) c
    let MY := StackOver.twoFibreProduct
      (stackActionQuotientForget Tgrp Y.stack Y.action) c
    let MZ := StackOver.twoFibreProduct
      (stackActionQuotientForget Tgrp Z.stack Z.action) c
    Nonempty
      (((show MX.X.toSchPseudofunctor ⟶ MY.X.toSchPseudofunctor from
            (stackActionMixedQuotientMapAlong Tgrp X.stack X.action c
              Y.stack Y.action f).left) ≫
          (show MY.X.toSchPseudofunctor ⟶ MZ.X.toSchPseudofunctor from
            (stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action c
              Z.stack Z.action g).left)) ≅
        (show MX.X.toSchPseudofunctor ⟶ MZ.X.toSchPseudofunctor from
          (stackActionMixedQuotientMapAlong Tgrp X.stack X.action c
            Z.stack Z.action h).left)) := by
  let PX := stackActionQuotientSlicePresentation Tgrp X.stack X.action
  let PY := stackActionQuotientSlicePresentation Tgrp Y.stack Y.action
  let PZ := stackActionQuotientSlicePresentation Tgrp Z.stack Z.action
  have hPX := stackActionQuotient_isStack Tgrp X.stack X.action PX.1 PX.2.val PX.2.property
  have hPY := stackActionQuotient_isStack Tgrp Y.stack Y.action PY.1 PY.2.val PY.2.property
  have hPZ := stackActionQuotient_isStack Tgrp Z.stack Z.action PZ.1 PZ.2.val PZ.2.property
  have hKgroupoid : ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      IsGroupoid ((quotientSlice
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
        (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj ⟨U⟩) := by
    intro U
    change IsGroupoid (QuotientStackObj
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) U.unop)
    infer_instance
  have hKS := quotientSlice_isStack
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  obtain ⟨eComp, heEdge, heVert⟩ :=
    stackActionQuotientSliceForgetComparison_comp Tgrp X.stack Y.stack Z.stack
      X.action Y.action Z.action f g h cell
  let θu := StackOver.ofSliceMapComp hPX.1 hPY.1 hKgroupoid hPX.2 hPY.2 hKS
    (stackActionQuotientSliceMap Tgrp X.stack Y.stack X.action Y.action f)
    (stackActionQuotientSliceForget Tgrp Y.stack Y.action)
    (stackActionQuotientSliceForget Tgrp X.stack X.action)
    (stackActionQuotientSliceForgetComparison Tgrp X.stack Y.stack X.action Y.action f)
    (stackActionQuotientSliceForgetComparison_base Tgrp X.stack Y.stack X.action Y.action f)
  let θv := StackOver.ofSliceMapComp hPY.1 hPZ.1 hKgroupoid hPY.2 hPZ.2 hKS
    (stackActionQuotientSliceMap Tgrp Y.stack Z.stack Y.action Z.action g)
    (stackActionQuotientSliceForget Tgrp Z.stack Z.action)
    (stackActionQuotientSliceForget Tgrp Y.stack Y.action)
    (stackActionQuotientSliceForgetComparison Tgrp Y.stack Z.stack Y.action Z.action g)
    (stackActionQuotientSliceForgetComparison_base Tgrp Y.stack Z.stack Y.action Z.action g)
  let θw := StackOver.ofSliceMapComp hPX.1 hPZ.1 hKgroupoid hPX.2 hPZ.2 hKS
    (stackActionQuotientSliceMap Tgrp X.stack Z.stack X.action Z.action h)
    (stackActionQuotientSliceForget Tgrp Z.stack Z.action)
    (stackActionQuotientSliceForget Tgrp X.stack X.action)
    (stackActionQuotientSliceForgetComparison Tgrp X.stack Z.stack X.action Z.action h)
    (stackActionQuotientSliceForgetComparison_base Tgrp X.stack Z.stack X.action Z.action h)
  let t := StackOver.ofSliceMapComp hPX.1 hPY.1 hPZ.1 hPX.2 hPY.2 hPZ.2
    (stackActionQuotientSliceMap Tgrp X.stack Y.stack X.action Y.action f)
    (stackActionQuotientSliceMap Tgrp Y.stack Z.stack Y.action Z.action g)
    (stackActionQuotientSliceMap Tgrp X.stack Z.stack X.action Z.action h)
    eComp heVert
  have htri : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : ((stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor).obj V),
      ((stackActionQuotientForget Tgrp Z.stack Z.action).left.app V).toFunctor.map
          ((t.hom.as.app V).toNatTrans.app x) ≫
        (θw.hom.as.app V).toNatTrans.app x =
      (θv.hom.as.app V).toNatTrans.app
          (((stackActionQuotientMap Tgrp X.stack Y.stack X.action Y.action f).left.app V).toFunctor.obj x) ≫
        (θu.hom.as.app V).toNatTrans.app x := by
    intro V x
    have h := congrArg (fun z => (z.as.app V).toNatTrans.app x)
      (StackOver.ofSliceMapComp_triangle hPX.1 hPY.1 hPZ.1 hKgroupoid
        hPX.2 hPY.2 hPZ.2 hKS
        (stackActionQuotientSliceMap Tgrp X.stack Y.stack X.action Y.action f)
        (stackActionQuotientSliceMap Tgrp Y.stack Z.stack Y.action Z.action g)
        (stackActionQuotientSliceMap Tgrp X.stack Z.stack X.action Z.action h)
        (stackActionQuotientSliceForget Tgrp X.stack X.action)
        (stackActionQuotientSliceForget Tgrp Y.stack Y.action)
        (stackActionQuotientSliceForget Tgrp Z.stack Z.action)
        eComp heVert
        (stackActionQuotientSliceForgetComparison Tgrp X.stack Y.stack X.action Y.action f)
        (stackActionQuotientSliceForgetComparison_base Tgrp X.stack Y.stack X.action Y.action f)
        (stackActionQuotientSliceForgetComparison Tgrp Y.stack Z.stack Y.action Z.action g)
        (stackActionQuotientSliceForgetComparison_base Tgrp Y.stack Z.stack Y.action Z.action g)
        (stackActionQuotientSliceForgetComparison Tgrp X.stack Z.stack X.action Z.action h)
        (stackActionQuotientSliceForgetComparison_base Tgrp X.stack Z.stack X.action Z.action h)
        heEdge)
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, Functor.associator_hom_app] at h
    dsimp only [θu, θv, θw, t, stackActionQuotientForget, stackActionQuotientMap] at h ⊢
    exact h.trans (Category.id_comp _)
  exact twoFibreProductBaseChange_comp
    (S := Spec (CommRingCat.of k))
    (X := stackActionQuotient Tgrp X.stack X.action)
    (Y := stackActionQuotient Tgrp Y.stack Y.action)
    (Z := stackActionQuotient Tgrp Z.stack Z.action)
    (W := quotientStackOver
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
    (B := C)
    (qX := stackActionQuotientForget Tgrp X.stack X.action)
    (qY := stackActionQuotientForget Tgrp Y.stack Y.action)
    (qZ := stackActionQuotientForget Tgrp Z.stack Z.action)
    c
    (stackActionQuotientMap Tgrp X.stack Y.stack X.action Y.action f)
    (stackActionQuotientMap Tgrp Y.stack Z.stack Y.action Z.action g)
    (stackActionQuotientMap Tgrp X.stack Z.stack X.action Z.action h)
    θu θv θw t htri

end HodgeAtoms.Stack

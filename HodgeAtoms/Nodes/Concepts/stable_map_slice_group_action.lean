module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.cat_strongTrans_eq_of_transport
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.comp
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.schemeStackPullbackPair_hasTransportNaturality
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionActionApp_mul
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionActionApp_pairMap_mul
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionActionMorphism_one_act
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionUnitSection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- The group scheme acts on the extension of a stack with a strict slice action. -/
def sliceExtensionDmStackGroupAction {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F) :
    DmStackGroupAction (G := T.X) (StackOver.ofSlice F hG hS).X
      (StackOver.ofSlice F hG hS).toBase := by
  let M := StackOver.ofSlice F hG hS
  let prod := groupSchemeActionProduct T.X M
  let groupBase : StackInGroupoids.Hom (schemeStack T.X.left) (schemeStack S) := groupToBase
  let sqBase : StackInGroupoids.Hom (gSq (G := T.X)) (schemeStack S) := gSqToS
  let sq₁ : StackInGroupoids.Hom (gSq (G := T.X)) (schemeStack T.X.left) := gSqFst
  let sq₂ : StackInGroupoids.Hom (gSq (G := T.X)) (schemeStack T.X.left) := gSqSnd
  let trip₁ : StackInGroupoids.Hom (tripDom (G := T.X) M.toBase) (gSq (G := T.X)) := tripFst M.toBase
  let trip₂ : StackInGroupoids.Hom (tripDom (G := T.X) M.toBase) M.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sqBase M.toBase
  let nested := twoFibreProductStack groupBase prod.toBase
  let nested₁ : StackInGroupoids.Hom nested (schemeStack T.X.left) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} groupBase prod.toBase
  let nested₂ : StackInGroupoids.Hom nested prod.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} groupBase prod.toBase
  let smul := sliceExtensionActionMorphism hG hS act
  let unitMap := sliceExtensionUnitSection T M
  let mulStack := groupSquareMultiplication T.X
  have hCompare : overStackMap (fst T.X T.X) ≫ₛ groupBase =
      overStackMap (snd T.X T.X) ≫ₛ groupBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change (x.down.as ≫ (fst T.X T.X).left) ≫ T.X.hom =
      (x.down.as ≫ (snd T.X T.X).left) ≫ T.X.hom
    rw [Category.assoc, Category.assoc, Over.w (fst T.X T.X), Over.w (snd T.X T.X)]
  let compare : StackInGroupoids.Hom (overStack (T.X ⊗ T.X)) (gSq (G := T.X)) :=
    schemeStackPullbackPair (f := groupBase) (g := groupBase) _ _ hCompare
  have hMulBase : mulStack ≫ₛ groupBase = sqBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Over.w (groupSquarePoint T.X ⟨op V⟩ x ≫ μ[T.X])
  have hMul : (trip₁ ≫ₛ mulStack) ≫ₛ groupBase = trip₂ ≫ₛ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (Over.w (groupSquarePoint T.X ⟨op V⟩ x.fst ≫ μ[T.X])).trans
      (Discrete.eq_of_hom x.iso.hom)
  have hAct : nested₁ ≫ₛ groupBase = (nested₂ ≫ₛ smul) ≫ₛ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hDrop : (trip₁ ≫ₛ sq₂) ≫ₛ groupBase = trip₂ ≫ₛ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (Discrete.eq_of_hom x.fst.iso.inv).trans (Discrete.eq_of_hom x.iso.hom)
  let drop := schemeStackPullbackPair (f := groupBase) (g := M.toBase) (trip₁ ≫ₛ sq₂) trip₂ hDrop
  have hAssoc : (trip₁ ≫ₛ sq₁) ≫ₛ groupBase = drop ≫ₛ prod.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let mulWhisker : StackInGroupoids.Hom (tripDom (G := T.X) M.toBase) prod.X :=
    schemeStackPullbackPair (f := groupBase) (g := M.toBase) _ _ hMul
  let actWhisker : StackInGroupoids.Hom nested prod.X :=
    schemeStackPullbackPair (f := groupBase) (g := M.toBase) _ _ hAct
  let assoc : StackInGroupoids.Hom (tripDom (G := T.X) M.toBase) nested :=
    schemeStackPullbackPair (f := groupBase) (g := prod.toBase) _ _ hAssoc
  refine {
    smul := smul
    smul_over := private sliceExtensionActionMorphism_over hG hS act
    unitMap := unitMap
    unitMap_fst := ?_
    unitMap_snd := private sliceExtensionUnitSection_proj T hG hS
    one_smul := private sliceExtensionActionMorphism_one_act hG hS act
    schemeProdCompare := compare
    schemeProdCompare_fst := schemeStackPullbackPair_fst _ _ hCompare
    schemeProdCompare_snd := schemeStackPullbackPair_snd _ _ hCompare
    mulStack := mulStack
    mulStack_eq_monoidal := ?_
    mulStack_over := hMulBase
    mulWhisker := mulWhisker
    mulWhisker_fst := schemeStackPullbackPair_fst _ _ hMul
    mulWhisker_snd := schemeStackPullbackPair_snd _ _ hMul
    actWhisker := actWhisker
    actWhisker_fst := schemeStackPullbackPair_fst _ _ hAct
    actWhisker_snd := schemeStackPullbackPair_snd _ _ hAct
    assoc := assoc
    assoc_fst := schemeStackPullbackPair_fst _ _ hAssoc
    assoc_snd_fst := ?_
    assoc_snd_snd := ?_
    mul_smul := ?_
    faceDrop := drop
    faceDrop_fst := schemeStackPullbackPair_fst _ _ hDrop
    faceDrop_snd := schemeStackPullbackPair_snd _ _ hDrop }
  · apply strongTrans_eq_of_pt (P := yoneda.obj T.X.left)
    intro V x
    rfl
  · apply strongTrans_eq_of_pt (P := yoneda.obj T.X.left)
    intro V x
    let y := (compare.app ⟨op V⟩).toFunctor.obj x
    let a : Over.mk (y.fst.down.as ≫ T.X.hom) ⟶ T.X ⊗ T.X :=
      Over.homMk x.down.as (by
        change x.down.as ≫ (T.X ⊗ T.X).hom = (x.down.as ≫ (fst T.X T.X).left) ≫ T.X.hom
        rw [Category.assoc, Over.w (fst T.X T.X)])
    have h : groupSquarePoint T.X ⟨op V⟩ y = a := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (CartesianMonoidalCategory.lift_fst _ _).trans (Over.OverMorphism.ext rfl)
      · exact (CartesianMonoidalCategory.lift_snd _ _).trans (Over.OverMorphism.ext rfl)
    exact congrArg (fun k => (k ≫ μ[T.X]).left) h
  · have h : assoc ≫ₛ nested₂ = drop := schemeStackPullbackPair_snd _ _ hAssoc
    exact (congrArg (fun k => k ≫ₛ actFst M.toBase) h).trans
      (schemeStackPullbackPair_fst _ _ hDrop)
  · have h : assoc ≫ₛ nested₂ = drop := schemeStackPullbackPair_snd _ _ hAssoc
    exact (congrArg (fun k => k ≫ₛ groupSchemeActionProjectionPseudofunctor T.X M) h).trans
      (schemeStackPullbackPair_snd _ _ hDrop)
  · let K := tripDom (G := T.X) M.toBase
    let first := mulWhisker ≫ₛ smul
    let second := (assoc ≫ₛ actWhisker) ≫ₛ smul
    let action (V : LocallyDiscrete Scheme.{u}ᵒᵖ) := sliceExtensionActionApp hG hS act V
    let point₁ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.toSchPseudofunctor.obj V) :
        Over.mk (M.str x.snd) ⟶ T.X :=
      Over.homMk x.fst.fst.down.as (Discrete.eq_of_hom x.iso.hom)
    let point₂ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.toSchPseudofunctor.obj V) :
        Over.mk (M.str x.snd) ⟶ T.X :=
      Over.homMk x.fst.snd.down.as
        ((Discrete.eq_of_hom x.fst.iso.inv).trans (Discrete.eq_of_hom x.iso.hom))
    have hprod (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.toSchPseudofunctor.obj V) :
        ((mulStack.app V).toFunctor.obj x.fst).down.as = (point₁ V x * point₂ V x).left :=
      groupSquareMultiplication_point T.X V x.fst (point₁ V x) (point₂ V x) rfl rfl
    have pairObjExt (V : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : prod.X.toSchPseudofunctor.obj V}
        (hf : x.fst = y.fst) (hs : x.snd = y.snd) : x = y := by
      cases x
      cases y
      cases hf
      cases hs
      congr 1
      exact Iso.ext Discrete.hom_eq
    have pairHomHEq (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        {x x' y y' : prod.X.toSchPseudofunctor.obj V}
        {f : x ⟶ y} {g : x' ⟶ y'} (hx : x = x') (hy : y = y') (hs : HEq f.snd g.snd) :
        HEq f g := by
      subst x'
      subst y'
      exact heq_of_eq (CategoricalPullback.hom_ext Discrete.hom_eq (eq_of_heq hs))
    have mapHEq (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        {x x' y y' : prod.X.toSchPseudofunctor.obj V}
        {f : x ⟶ y} {g : x' ⟶ y'} (hx : x = x') (hy : y = y') (h : HEq f g) :
        HEq ((action V).map f) ((action V).map g) := by
      subst x'
      subst y'
      cases eq_of_heq h
      rfl
    have hmulPair (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.toSchPseudofunctor.obj V) :
        (mulWhisker.app V).toFunctor.obj x =
          stackActionPair T M V x.snd (point₁ V x * point₂ V x) :=
      pairObjExt V (ULift.ext (Discrete.ext (hprod V x))) rfl
    have hinnerPair (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.toSchPseudofunctor.obj V) :
        ((assoc.app V).toFunctor.obj x).snd = stackActionPair T M V x.snd (point₂ V x) :=
      pairObjExt V rfl rfl
    have houterPair (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.toSchPseudofunctor.obj V) :
        ((assoc ≫ₛ actWhisker).app V).toFunctor.obj x =
          stackActionPair T M V ((action V).obj (stackActionPair T M V x.snd (point₂ V x)))
            (point₁ V x) :=
      pairObjExt V rfl (congrArg (action V).obj (hinnerPair V x))
    have happ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) : first.app V = second.app V := by
      apply Cat.Hom.ext
      apply CategoryTheory.Functor.hext
      · intro x
        exact (congrArg (action V).obj (hmulPair V x)).trans
          ((sliceExtensionActionApp_mul hG hS act V x.snd (point₁ V x) (point₂ V x)).symm.trans
            (congrArg (action V).obj (houterPair V x)).symm)
      · intro x y k
        have h₁ : (point₁ V x).left = (point₁ V y).left := Discrete.eq_of_hom k.fst.fst
        have h₂ : (point₂ V x).left = (point₂ V y).left := Discrete.eq_of_hom k.fst.snd
        have h₁₂ : (point₁ V x * point₂ V x).left = (point₁ V y * point₂ V y).left :=
          (hprod V x).symm.trans
            ((Discrete.eq_of_hom ((mulStack.app V).toFunctor.map k.fst)).trans (hprod V y))
        let inner := stackActionPairMap T M V k.snd (point₂ V x) (point₂ V y) h₂
        have hin : HEq (((assoc.app V).toFunctor.map k).snd) inner :=
          pairHomHEq V (hinnerPair V x) (hinnerPair V y) (HEq.rfl)
        have hleft := mapHEq V (hmulPair V x) (hmulPair V y)
          (pairHomHEq V (hmulPair V x) (hmulPair V y) (f := (mulWhisker.app V).toFunctor.map k)
            (g := stackActionPairMap T M V k.snd (point₁ V x * point₂ V x)
              (point₁ V y * point₂ V y) h₁₂) HEq.rfl)
        have hright := mapHEq V (houterPair V x) (houterPair V y)
          (pairHomHEq V (houterPair V x) (houterPair V y)
            (f := ((assoc ≫ₛ actWhisker).app V).toFunctor.map k)
            (g := stackActionPairMap T M V ((action V).map inner) (point₁ V x) (point₁ V y) h₁)
            (mapHEq V (hinnerPair V x) (hinnerPair V y) hin))
        exact hleft.trans ((sliceExtensionActionApp_pairMap_mul hG hS act V k.snd
          (point₁ V x) (point₂ V x) (point₁ V y) (point₂ V y) h₁ h₂ h₁₂).symm.trans
          hright.symm)
    let toOn (X : StackInGroupoids.{u}) :
        StackInGroupoidsOn.{u + 1, u, u, u + 1} Scheme.fppfTopology :=
      ⟨X.toSchPseudofunctor, fun U => X.isGroupoid U.unop, X.isStack⟩
    let mkOn {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y) :
        toOn X ⟶ toOn Y :=
      Bicategory.InducedBicategory.mkHom φ
    have mkOn_comp {X Y Z : StackInGroupoids.{u}}
        {φ : StackInGroupoids.Hom X Y} {ψ : StackInGroupoids.Hom Y Z}
        (hφ : StackMorphismHasTransportNaturality (mkOn φ))
        (hψ : StackMorphismHasTransportNaturality (mkOn ψ)) :
        StackMorphismHasTransportNaturality (mkOn (φ ≫ₛ ψ)) :=
      hφ.comp hψ
    have tripTransport : StackMorphismHasTransportNaturality (mkOn trip₂) := fun _ _ => ⟨rfl, rfl⟩
    have nestedTransport : StackMorphismHasTransportNaturality (mkOn nested₂) :=
      fun _ _ => ⟨rfl, rfl⟩
    have smulTransport : StackMorphismHasTransportNaturality (mkOn smul) := by
      intro V W v x
      let x' := (prod.X.toSchPseudofunctor.map v).toFunctor.obj x
      exact ⟨(act.fiber_pull_obj_of_eq v.as.unop x.snd
        (twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase M.toBase v.as x)
        (sliceExtensionActionGroupPoint hG hS V.as.unop x)
        (sliceExtensionActionGroupPoint hG hS W.as.unop x')
        (sliceExtensionActionGroupPoint_pull_heq hG hS v x)).symm, rfl⟩
    have mulTransport : StackMorphismHasTransportNaturality (mkOn mulWhisker) :=
      schemeStackPullbackPair_hasTransportNaturality (f := groupBase) (g := M.toBase)
        (trip₁ ≫ₛ mulStack) trip₂ hMul tripTransport
    have actTransport : StackMorphismHasTransportNaturality (mkOn actWhisker) :=
      schemeStackPullbackPair_hasTransportNaturality (f := groupBase) (g := M.toBase)
        nested₁ (nested₂ ≫ₛ smul) hAct (mkOn_comp nestedTransport smulTransport)
    have dropTransport : StackMorphismHasTransportNaturality (mkOn drop) :=
      schemeStackPullbackPair_hasTransportNaturality (f := groupBase) (g := M.toBase)
        (trip₁ ≫ₛ sq₂) trip₂ hDrop tripTransport
    have assocTransport : StackMorphismHasTransportNaturality (mkOn assoc) :=
      schemeStackPullbackPair_hasTransportNaturality (f := groupBase) (g := prod.toBase)
        (trip₁ ≫ₛ sq₁) drop hAssoc dropTransport
    have firstTransport : StackMorphismHasTransportNaturality (mkOn first) :=
      mkOn_comp mulTransport smulTransport
    have secondTransport : StackMorphismHasTransportNaturality (mkOn second) :=
      mkOn_comp (mkOn_comp assocTransport actTransport) smulTransport
    exact congrArg Bicategory.InducedBicategory.Hom.hom
      (cat_strongTrans_eq_of_transport (α := mkOn first) (β := mkOn second)
        happ firstTransport secondTransport)


end HodgeAtoms

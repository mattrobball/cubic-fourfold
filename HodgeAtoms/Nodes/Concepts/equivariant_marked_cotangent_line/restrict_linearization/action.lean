module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- A homomorphism `ρ : G' ⟶ G` of group schemes restricts a `G`-action on a stack to a
`G'`-action with action map `(ρ × id) ≫ smul`, and the faces of the action groupoid are
compatible with `ρ × ρ × id`. -/
theorem exists_restrictedDmStackGroupAction {S : Scheme.{u}} {G' G : Grp (Over S)} (ρ : G' ⟶ G)
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (action : DmStackGroupAction (G := G.X) X toBase) :
    ∃ (action' : DmStackGroupAction (G := G'.X) X toBase)
      (k3 : StackInGroupoids.Hom (tripDom (G := G'.X) toBase) (tripDom (G := G.X) toBase)),
      action'.smul =
          groupSchemeActionProductChangeGroup ρ.hom.hom ⟨X, toBase⟩ ≫ₛ action.smul ∧
        action'.unitMap ≫ₛ groupSchemeActionProductChangeGroup ρ.hom.hom ⟨X, toBase⟩ =
          action.unitMap ∧
        action'.mulWhisker ≫ₛ groupSchemeActionProductChangeGroup ρ.hom.hom ⟨X, toBase⟩ =
          k3 ≫ₛ action.mulWhisker ∧
        (action'.assoc ≫ₛ action'.actWhisker) ≫ₛ
            groupSchemeActionProductChangeGroup ρ.hom.hom ⟨X, toBase⟩ =
          k3 ≫ₛ (action.assoc ≫ₛ action.actWhisker) ∧
        action'.faceDrop ≫ₛ groupSchemeActionProductChangeGroup ρ.hom.hom ⟨X, toBase⟩ =
          k3 ≫ₛ action.faceDrop := by
  have cassoc : ∀ {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{u}) a b c
  let M : StackOver S := ⟨X, toBase⟩
  let f : G'.X ⟶ G.X := ρ.hom.hom
  let k := groupSchemeActionProductChangeGroup f M
  let prod' := groupSchemeActionProduct G'.X M
  let pr' : StackInGroupoids.Hom (groupSchemeActionProduct G'.X M).X X :=
    groupSchemeActionProjectionPseudofunctor G'.X M
  let pr : StackInGroupoids.Hom (groupSchemeActionProduct G.X M).X X :=
    groupSchemeActionProjectionPseudofunctor G.X M
  have kfst : k ≫ₛ actFst (G := G.X) toBase = actFst (G := G'.X) toBase ≫ₛ schemeStackMap f.left :=
    groupSchemeActionProductChangeGroup_fst f M
  have ksnd : k ≫ₛ pr = pr' := groupSchemeActionProductChangeGroup_snd f M
  let groupBase : StackInGroupoids.Hom (schemeStack G'.X.left) (schemeStack S) := groupToBase
  let sqBase : StackInGroupoids.Hom (gSq (G := G'.X)) (schemeStack S) := gSqToS
  let sq₁ : StackInGroupoids.Hom (gSq (G := G'.X)) (schemeStack G'.X.left) := gSqFst
  let sq₂ : StackInGroupoids.Hom (gSq (G := G'.X)) (schemeStack G'.X.left) := gSqSnd
  let trip₁ : StackInGroupoids.Hom (tripDom (G := G'.X) toBase) (gSq (G := G'.X)) := tripFst toBase
  let trip₂ : StackInGroupoids.Hom (tripDom (G := G'.X) toBase) X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sqBase toBase
  let nested := twoFibreProductStack groupBase prod'.toBase
  let nested₁ : StackInGroupoids.Hom nested (schemeStack G'.X.left) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} groupBase prod'.toBase
  let nested₂ : StackInGroupoids.Hom nested prod'.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} groupBase prod'.toBase
  let smul : StackInGroupoids.Hom prod'.X X := k ≫ₛ action.smul
  have hfBase : schemeStackMap f.left ≫ₛ (groupToBase (G := G.X)) = groupBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change (x.down.as ≫ f.left) ≫ G.X.hom = x.down.as ≫ G'.X.hom
    rw [Category.assoc, Over.w f]
  have hsmulOver : smul ≫ₛ toBase = prod'.toBase := by
    have h1 : smul ≫ₛ toBase = k ≫ₛ (groupSchemeActionProduct G.X M).toBase :=
      (cassoc k action.smul toBase).trans (congrArg (k ≫ₛ ·) action.smul_over)
    have h2 : k ≫ₛ (pr ≫ₛ toBase) = pr' ≫ₛ toBase :=
      (cassoc k pr toBase).symm.trans (congrArg (· ≫ₛ toBase) ksnd)
    exact h1.trans h2
  let unit₁ : StackInGroupoids.Hom X (schemeStack G'.X.left) :=
    toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G'.X]))
  have hUnit : unit₁ ≫ₛ groupBase = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor ≫ₛ toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change (((toBase.app (.mk (op V))).toFunctor.obj x).down.as ≫ (η[G'.X]).left) ≫ G'.X.hom =
      ((toBase.app (.mk (op V))).toFunctor.obj x).down.as
    rw [Category.assoc, Over.w (η[G'.X])]
    exact Category.comp_id _
  let unitMap : StackInGroupoids.Hom X prod'.X :=
    schemeStackPullbackPair (f := groupBase) (g := toBase) unit₁
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hUnit
  have ufst : unitMap ≫ₛ actFst (G := G'.X) toBase = unit₁ :=
    schemeStackPullbackPair_fst _ _ hUnit
  have usnd : unitMap ≫ₛ pr' = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor :=
    schemeStackPullbackPair_snd _ _ hUnit
  have hηf : schemeStackMap ((Over.forget S).map (η[G'.X])) ≫ₛ schemeStackMap f.left =
      schemeStackMap ((Over.forget S).map (η[G.X])) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj G.X.left)
    intro V x
    change (x.down.as ≫ (η[G'.X]).left) ≫ f.left = x.down.as ≫ (η[G.X]).left
    rw [Category.assoc, ← Over.comp_left, IsMonHom.one_hom f]
  have hunitk : unitMap ≫ₛ k = action.unitMap := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · rw [action.unitMap_fst]
      refine (cassoc unitMap k _).trans ((congrArg (unitMap ≫ₛ ·) kfst).trans ?_)
      refine (cassoc unitMap _ _).symm.trans ?_
      rw [ufst]
      exact (cassoc toBase _ _).trans (congrArg (toBase ≫ₛ ·) hηf)
    · rw [action.unitMap_snd]
      exact (cassoc unitMap k _).trans ((congrArg (unitMap ≫ₛ ·) ksnd).trans usnd)
  have hCompare : overStackMap (fst G'.X G'.X) ≫ₛ groupBase =
      overStackMap (snd G'.X G'.X) ≫ₛ groupBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change (x.down.as ≫ (fst G'.X G'.X).left) ≫ G'.X.hom =
      (x.down.as ≫ (snd G'.X G'.X).left) ≫ G'.X.hom
    rw [Category.assoc, Category.assoc, Over.w (fst G'.X G'.X), Over.w (snd G'.X G'.X)]
  let compare : StackInGroupoids.Hom (overStack (G'.X ⊗ G'.X)) (gSq (G := G'.X)) :=
    schemeStackPullbackPair (f := groupBase) (g := groupBase) _ _ hCompare
  let mulStack := groupSquareMultiplication G'.X
  have hMulBase : mulStack ≫ₛ groupBase = sqBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    have h : (((groupSquareMultiplication G'.X).app (.mk (op V))).toFunctor.obj x).down.as =
        (groupSquarePoint G'.X (.mk (op V)) x ≫ μ[G'.X]).left :=
      groupSquareMultiplication_point G'.X (.mk (op V)) x
        (Over.homMk x.fst.down.as rfl)
        (Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.inv)) rfl rfl
    change (((groupSquareMultiplication G'.X).app (.mk (op V))).toFunctor.obj x).down.as ≫
      G'.X.hom = x.fst.down.as ≫ G'.X.hom
    rw [h]
    exact Over.w (groupSquarePoint G'.X (.mk (op V)) x ≫ μ[G'.X])
  have hMul : (trip₁ ≫ₛ mulStack) ≫ₛ groupBase = trip₂ ≫ₛ toBase := by
    refine (cassoc trip₁ mulStack groupBase).trans ((congrArg (trip₁ ≫ₛ ·) hMulBase).trans ?_)
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hAct : nested₁ ≫ₛ groupBase = (nested₂ ≫ₛ smul) ≫ₛ toBase := by
    have h : nested₁ ≫ₛ groupBase = nested₂ ≫ₛ prod'.toBase := by
      apply strongTrans_eq_of_pt (P := yoneda.obj S)
      intro V x
      exact Discrete.eq_of_hom x.iso.hom
    exact h.trans ((congrArg (nested₂ ≫ₛ ·) hsmulOver).symm.trans (cassoc nested₂ smul toBase).symm)
  have hDrop : (trip₁ ≫ₛ sq₂) ≫ₛ groupBase = trip₂ ≫ₛ toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (Discrete.eq_of_hom x.fst.iso.inv).trans (Discrete.eq_of_hom x.iso.hom)
  let drop : StackInGroupoids.Hom (tripDom (G := G'.X) toBase) prod'.X :=
    schemeStackPullbackPair (f := groupBase) (g := toBase) (trip₁ ≫ₛ sq₂) trip₂ hDrop
  have hAssoc : (trip₁ ≫ₛ sq₁) ≫ₛ groupBase = drop ≫ₛ prod'.toBase := by
    have h1 : drop ≫ₛ prod'.toBase = trip₂ ≫ₛ toBase := by
      have h2 : drop ≫ₛ pr' = trip₂ := schemeStackPullbackPair_snd _ _ hDrop
      exact (cassoc drop pr' toBase).symm.trans (congrArg (· ≫ₛ toBase) h2)
    refine Eq.trans ?_ h1.symm
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let mulWhisker : StackInGroupoids.Hom (tripDom (G := G'.X) toBase) prod'.X :=
    schemeStackPullbackPair (f := groupBase) (g := toBase) _ _ hMul
  let actWhisker : StackInGroupoids.Hom nested prod'.X :=
    schemeStackPullbackPair (f := groupBase) (g := toBase) _ _ hAct
  let assoc : StackInGroupoids.Hom (tripDom (G := G'.X) toBase) nested :=
    schemeStackPullbackPair (f := groupBase) (g := prod'.toBase) _ _ hAssoc
  have mfst : mulWhisker ≫ₛ actFst (G := G'.X) toBase = trip₁ ≫ₛ mulStack :=
    schemeStackPullbackPair_fst _ _ hMul
  have msnd : mulWhisker ≫ₛ pr' = trip₂ := schemeStackPullbackPair_snd _ _ hMul
  have wfst : actWhisker ≫ₛ actFst (G := G'.X) toBase = nested₁ :=
    schemeStackPullbackPair_fst _ _ hAct
  have wsnd : actWhisker ≫ₛ pr' = nested₂ ≫ₛ smul := schemeStackPullbackPair_snd _ _ hAct
  have afst : assoc ≫ₛ nested₁ = trip₁ ≫ₛ sq₁ := schemeStackPullbackPair_fst _ _ hAssoc
  have asnd : assoc ≫ₛ nested₂ = drop := schemeStackPullbackPair_snd _ _ hAssoc
  have dfst : drop ≫ₛ actFst (G := G'.X) toBase = trip₁ ≫ₛ sq₂ :=
    schemeStackPullbackPair_fst _ _ hDrop
  have dsnd : drop ≫ₛ pr' = trip₂ := schemeStackPullbackPair_snd _ _ hDrop
  have assfst : (assoc ≫ₛ nested₂) ≫ₛ actFst (G := G'.X) toBase = trip₁ ≫ₛ sq₂ := by
    rw [asnd, dfst]
  have asssnd : (assoc ≫ₛ nested₂) ≫ₛ pr' = trip₂ := by
    rw [asnd, dsnd]
  -- the map `ρ × ρ` on the stack squares and `ρ × ρ × id` on the triple domains
  have hρρ : (gSqFst (G := G'.X) ≫ₛ schemeStackMap f.left) ≫ₛ (groupToBase (G := G.X)) =
      (gSqSnd (G := G'.X) ≫ₛ schemeStackMap f.left) ≫ₛ (groupToBase (G := G.X)) := by
    refine (cassoc _ _ _).trans ((congrArg (gSqFst (G := G'.X) ≫ₛ ·) hfBase).trans
      (Eq.trans ?_ ((cassoc _ _ _).trans (congrArg (gSqSnd (G := G'.X) ≫ₛ ·) hfBase)).symm))
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let ρρ : StackInGroupoids.Hom (gSq (G := G'.X)) (gSq (G := G.X)) :=
    schemeStackPullbackPair (f := groupToBase (G := G.X)) (g := groupToBase (G := G.X)) _ _ hρρ
  have ρfst : ρρ ≫ₛ gSqFst (G := G.X) = sq₁ ≫ₛ schemeStackMap f.left :=
    schemeStackPullbackPair_fst _ _ hρρ
  have ρsnd : ρρ ≫ₛ gSqSnd (G := G.X) = sq₂ ≫ₛ schemeStackMap f.left :=
    schemeStackPullbackPair_snd _ _ hρρ
  have hk3 : (trip₁ ≫ₛ ρρ) ≫ₛ (gSqToS (G := G.X)) = trip₂ ≫ₛ toBase := by
    have h1 : ρρ ≫ₛ (gSqToS (G := G.X)) = sqBase := by
      refine (cassoc ρρ (gSqFst (G := G.X)) (groupToBase (G := G.X))).symm.trans ?_
      rw [ρfst]
      exact (cassoc _ _ _).trans (congrArg (sq₁ ≫ₛ ·) hfBase)
    refine (cassoc trip₁ ρρ _).trans ((congrArg (trip₁ ≫ₛ ·) h1).trans ?_)
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let k3 : StackInGroupoids.Hom (tripDom (G := G'.X) toBase) (tripDom (G := G.X) toBase) :=
    schemeStackPullbackPair (f := gSqToS (G := G.X)) (g := toBase) _ _ hk3
  have k3fst : k3 ≫ₛ tripFst (G := G.X) toBase = trip₁ ≫ₛ ρρ :=
    schemeStackPullbackPair_fst _ _ hk3
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G.X)) toBase =
      trip₂ := schemeStackPullbackPair_snd _ _ hk3
  have k3sq₁ : k3 ≫ₛ (tripFst (G := G.X) toBase ≫ₛ gSqFst (G := G.X)) =
      (trip₁ ≫ₛ sq₁) ≫ₛ schemeStackMap f.left := by
    rw [← cassoc, k3fst, cassoc, ρfst, ← cassoc]
  have k3sq₂ : k3 ≫ₛ (tripFst (G := G.X) toBase ≫ₛ gSqSnd (G := G.X)) =
      (trip₁ ≫ₛ sq₂) ≫ₛ schemeStackMap f.left := by
    rw [← cassoc, k3fst, cassoc, ρsnd, ← cassoc]
  have hmulρ : ρρ ≫ₛ action.mulStack = mulStack ≫ₛ schemeStackMap f.left := by
    apply strongTrans_eq_of_pt (P := yoneda.obj G.X.left)
    intro V x
    let g₁ : Over.mk (x.fst.down.as ≫ G'.X.hom) ⟶ G'.X := Over.homMk x.fst.down.as rfl
    let g₂ : Over.mk (x.fst.down.as ≫ G'.X.hom) ⟶ G'.X :=
      Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.inv)
    let z : (overStack (G.X ⊗ G.X)).toSchPseudofunctor.obj (.mk (op V)) :=
      ⟨⟨(lift (g₁ ≫ f) (g₂ ≫ f)).left⟩⟩
    have z₁ : (lift (g₁ ≫ f) (g₂ ≫ f)).left ≫ (fst G.X G.X).left = x.fst.down.as ≫ f.left := by
      rw [← Over.comp_left, lift_fst]
      rfl
    have z₂ : (lift (g₁ ≫ f) (g₂ ≫ f)).left ≫ (snd G.X G.X).left = x.snd.down.as ≫ f.left := by
      rw [← Over.comp_left, lift_snd]
      rfl
    have hext : ∀ a b : (gSq (G := G.X)).toSchPseudofunctor.obj (.mk (op V)),
        a.fst = b.fst → a.snd = b.snd → a = b := by
      intro a b ha hb
      cases a
      cases b
      cases ha
      cases hb
      congr 1
      exact Iso.ext Discrete.hom_eq
    have hz : (action.schemeProdCompare.app (.mk (op V))).toFunctor.obj z =
        (ρρ.app (.mk (op V))).toFunctor.obj x := by
      refine hext _ _ ?_ ?_
      · have h1 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
          action.schemeProdCompare_fst) z
        have h2 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor) ρfst) x
        refine h1.trans (Eq.trans ?_ h2.symm)
        exact ULift.ext (Discrete.ext z₁)
      · have h1 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
          action.schemeProdCompare_snd) z
        have h2 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor) ρsnd) x
        refine h1.trans (Eq.trans ?_ h2.symm)
        exact ULift.ext (Discrete.ext z₂)
    have h3 := Functor.congr_obj (congrArg (fun t => (t.app (.mk (op V))).toFunctor)
      action.mulStack_eq_monoidal) z
    have h4 : (groupSquarePoint G'.X (.mk (op V)) x ≫ μ[G'.X]) ≫ f =
        lift (g₁ ≫ f) (g₂ ≫ f) ≫ μ[G.X] := by
      rw [Category.assoc, IsMonHom.mul_hom f, ← Category.assoc]
      exact congrArg (· ≫ μ[G.X]) (lift_map g₁ g₂ f f)
    have h5 : (((groupSquareMultiplication G'.X).app (.mk (op V))).toFunctor.obj x).down.as =
        (groupSquarePoint G'.X (.mk (op V)) x ≫ μ[G'.X]).left :=
      groupSquareMultiplication_point G'.X (.mk (op V)) x g₁ g₂ rfl rfl
    have h6 := congrArg (fun y => ((action.mulStack.app (.mk (op V))).toFunctor.obj y).down.as) hz
    refine h6.symm.trans ((congrArg (fun y => y.down.as) h3).trans ?_)
    change (lift (g₁ ≫ f) (g₂ ≫ f)).left ≫ (μ[G.X]).left =
      (((groupSquareMultiplication G'.X).app (.mk (op V))).toFunctor.obj x).down.as ≫ f.left
    rw [h5, ← Over.comp_left, ← Over.comp_left, h4]
  have hmk : mulWhisker ≫ₛ k = k3 ≫ₛ action.mulWhisker := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · have l : (mulWhisker ≫ₛ k) ≫ₛ actFst (G := G.X) toBase =
          trip₁ ≫ₛ (mulStack ≫ₛ schemeStackMap f.left) := by
        rw [cassoc, kfst, ← cassoc, mfst, cassoc]
      have r : (k3 ≫ₛ action.mulWhisker) ≫ₛ actFst (G := G.X) toBase =
          trip₁ ≫ₛ (ρρ ≫ₛ action.mulStack) := by
        rw [cassoc, action.mulWhisker_fst, ← cassoc, k3fst, cassoc]
      rw [l, r, hmulρ]
    · have l : (mulWhisker ≫ₛ k) ≫ₛ pr = trip₂ := by rw [cassoc, ksnd, msnd]
      have r : (k3 ≫ₛ action.mulWhisker) ≫ₛ pr = trip₂ := by
        rw [cassoc, action.mulWhisker_snd, k3snd]
      exact l.trans r.symm
  have hnk : (assoc ≫ₛ nested₂) ≫ₛ k =
      k3 ≫ₛ (action.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G.X))
        (groupSchemeActionProduct G.X M).toBase) := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · have l : ((assoc ≫ₛ nested₂) ≫ₛ k) ≫ₛ actFst (G := G.X) toBase =
          (trip₁ ≫ₛ sq₂) ≫ₛ schemeStackMap f.left := by
        rw [cassoc, kfst, ← cassoc, assfst]
      refine l.trans (k3sq₂.symm.trans ?_)
      exact (congrArg (k3 ≫ₛ ·) action.assoc_snd_fst.symm).trans (cassoc _ _ _).symm
    · have l : ((assoc ≫ₛ nested₂) ≫ₛ k) ≫ₛ pr = trip₂ := by rw [cassoc, ksnd, asssnd]
      refine l.trans (k3snd.symm.trans ?_)
      exact (congrArg (k3 ≫ₛ ·) action.assoc_snd_snd.symm).trans (cassoc _ _ _).symm
  have hwk : (assoc ≫ₛ actWhisker) ≫ₛ k = k3 ≫ₛ (action.assoc ≫ₛ action.actWhisker) := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · have l : ((assoc ≫ₛ actWhisker) ≫ₛ k) ≫ₛ actFst (G := G.X) toBase =
          (trip₁ ≫ₛ sq₁) ≫ₛ schemeStackMap f.left := by
        rw [cassoc, kfst, ← cassoc, cassoc assoc, wfst, afst]
      refine l.trans (k3sq₁.symm.trans ?_)
      have r : (action.assoc ≫ₛ action.actWhisker) ≫ₛ actFst (G := G.X) toBase =
          tripFst (G := G.X) toBase ≫ₛ gSqFst (G := G.X) :=
        (cassoc _ _ _).trans ((congrArg (action.assoc ≫ₛ ·) action.actWhisker_fst).trans
          action.assoc_fst)
      exact (congrArg (k3 ≫ₛ ·) r.symm).trans (cassoc _ _ _).symm
    · have l : ((assoc ≫ₛ actWhisker) ≫ₛ k) ≫ₛ pr = ((assoc ≫ₛ nested₂) ≫ₛ k) ≫ₛ action.smul := by
        rw [cassoc, ksnd, cassoc assoc, wsnd, cassoc (assoc ≫ₛ nested₂), cassoc assoc]
      have r : (action.assoc ≫ₛ action.actWhisker) ≫ₛ pr =
          (action.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G.X))
            (groupSchemeActionProduct G.X M).toBase) ≫ₛ action.smul :=
        (cassoc _ _ _).trans ((congrArg (action.assoc ≫ₛ ·) action.actWhisker_snd).trans
          (cassoc _ _ _).symm)
      refine l.trans ((congrArg (· ≫ₛ action.smul) hnk).trans ?_)
      exact (cassoc _ _ _).trans ((congrArg (k3 ≫ₛ ·) r.symm).trans (cassoc _ _ _).symm)
  have hdk : drop ≫ₛ k = k3 ≫ₛ action.faceDrop := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · have l : (drop ≫ₛ k) ≫ₛ actFst (G := G.X) toBase =
          (trip₁ ≫ₛ sq₂) ≫ₛ schemeStackMap f.left := by
        rw [cassoc, kfst, ← cassoc, dfst]
      refine l.trans (k3sq₂.symm.trans ?_)
      exact (congrArg (k3 ≫ₛ ·) action.faceDrop_fst.symm).trans (cassoc _ _ _).symm
    · have l : (drop ≫ₛ k) ≫ₛ pr = trip₂ := by rw [cassoc, ksnd, dsnd]
      refine l.trans (k3snd.symm.trans ?_)
      exact (congrArg (k3 ≫ₛ ·) action.faceDrop_snd.symm).trans (cassoc _ _ _).symm
  have hmul_smul : mulWhisker ≫ₛ smul = (assoc ≫ₛ actWhisker) ≫ₛ smul := by
    refine (cassoc mulWhisker k action.smul).symm.trans ?_
    refine (congrArg (· ≫ₛ action.smul) hmk).trans ?_
    refine (cassoc _ _ _).trans ((congrArg (k3 ≫ₛ ·) action.mul_smul).trans ?_)
    refine (cassoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ₛ action.smul) hwk.symm).trans (cassoc _ _ _)
  refine ⟨
    { smul := smul
      smul_over := hsmulOver
      unitMap := unitMap
      unitMap_fst := ufst
      unitMap_snd := usnd
      one_smul := (cassoc unitMap k action.smul).symm.trans
        ((congrArg (· ≫ₛ action.smul) hunitk).trans action.one_smul)
      schemeProdCompare := compare
      schemeProdCompare_fst := schemeStackPullbackPair_fst _ _ hCompare
      schemeProdCompare_snd := schemeStackPullbackPair_snd _ _ hCompare
      mulStack := mulStack
      mulStack_eq_monoidal := ?_
      mulStack_over := hMulBase
      mulWhisker := mulWhisker
      mulWhisker_fst := mfst
      mulWhisker_snd := msnd
      actWhisker := actWhisker
      actWhisker_fst := wfst
      actWhisker_snd := wsnd
      assoc := assoc
      assoc_fst := afst
      assoc_snd_fst := assfst
      assoc_snd_snd := asssnd
      mul_smul := hmul_smul
      faceDrop := drop
      faceDrop_fst := dfst
      faceDrop_snd := dsnd }, k3, rfl, hunitk, hmk, hwk, hdk⟩
  apply strongTrans_eq_of_pt (P := yoneda.obj G'.X.left)
  intro V x
  let y := (compare.app (.mk (op V))).toFunctor.obj x
  have e1 : y.fst.down.as = x.down.as ≫ (fst G'.X G'.X).left :=
    congrArg (fun w => w.down.as) (Functor.congr_obj (congrArg
      (fun t => (t.app (.mk (op V))).toFunctor) (schemeStackPullbackPair_fst _ _ hCompare)) x)
  have e2 : y.snd.down.as = x.down.as ≫ (snd G'.X G'.X).left :=
    congrArg (fun w => w.down.as) (Functor.congr_obj (congrArg
      (fun t => (t.app (.mk (op V))).toFunctor) (schemeStackPullbackPair_snd _ _ hCompare)) x)
  let a : Over.mk (y.fst.down.as ≫ G'.X.hom) ⟶ G'.X ⊗ G'.X :=
    Over.homMk x.down.as (by
      change x.down.as ≫ (G'.X ⊗ G'.X).hom = y.fst.down.as ≫ G'.X.hom
      rw [e1, Category.assoc, Over.w (fst G'.X G'.X)])
  have h : groupSquarePoint G'.X (.mk (op V)) y = a := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (lift_fst _ _).trans (Over.OverMorphism.ext e1)
    · exact (lift_snd _ _).trans (Over.OverMorphism.ext e2)
  have h7 : (((groupSquareMultiplication G'.X).app (.mk (op V))).toFunctor.obj y).down.as =
      (groupSquarePoint G'.X (.mk (op V)) y ≫ μ[G'.X]).left :=
    groupSquareMultiplication_point G'.X (.mk (op V)) y
      (Over.homMk y.fst.down.as rfl)
      (Over.homMk y.snd.down.as (Discrete.eq_of_hom y.iso.inv)) rfl rfl
  change (((groupSquareMultiplication G'.X).app (.mk (op V))).toFunctor.obj y).down.as =
    x.down.as ≫ (μ[G'.X]).left
  rw [h7, h]
  rfl

end HodgeAtoms

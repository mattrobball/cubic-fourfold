module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_point
import HodgeAtoms.Nodes.Concepts.scheme_stack_map_to_scheme_pullback_projections
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp


set_option backward.isDefEq.respectTransparency false in
/-- The action morphism on a scheme induces a map of stacks over the base,
with the original action on test points over every base map. -/
theorem schemeTargetActionMap {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] :
    let M : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
    ∃ a : StackInGroupoids.Hom (groupSchemeActionProduct T.X M).X M.X,
      a ≫ₛ M.toBase = (groupSchemeActionProduct T.X M).toBase ∧
      ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op V⟩)
        {k : V ⟶ S} (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left → z.snd.down.as = y.left →
        ((a.app ⟨op V⟩).toFunctor.obj z).down.as = (g • y).left := by
  intro M
  let prod := groupSchemeActionProduct T.X M
  let groupBase : StackInGroupoids.Hom (schemeStack T.X.left) (schemeStack S) := groupToBase
  let pr := groupSchemeActionProjectionPseudofunctor T.X M
  let f := actFst (G := T.X) M.toBase
  have hw : pr ≫ₛ M.toBase = f ≫ₛ groupBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V z
    exact Discrete.eq_of_hom z.iso.inv
  let pair := schemeStackMapToSchemePullback (K := prod.X) Y.hom T.X.hom pr f hw
  let smul : StackInGroupoids.Hom prod.X M.X := pair ≫ₛ schemeStackMap
    (((TargetPresheafAction.ofModObj T Y).act T.X (𝟙 T.X)).hom ≫ pullback.fst Y.hom T.X.hom)
  have ev (V : Scheme.{u}) (z : prod.X.toSchPseudofunctor.obj ⟨op V⟩)
      {k : V ⟶ S} (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y)
      (hg : z.fst.down.as = g.left) (hy : z.snd.down.as = y.left) :
      ((smul.app ⟨op V⟩).toFunctor.obj z).down.as = (g • y).left := by
    have h := schemeStackMapToSchemePullbackProjections (K := prod.X) Y.hom T.X.hom pr f hw ⟨op V⟩ z
    have e := schemeTargetAction_point (V := Over.mk k) T Y T.X (𝟙 T.X)
      (((pair.app ⟨op V⟩).toFunctor.obj z).down.as) g y (h.2.1.trans hg) (h.1.trans hy)
    rw [Category.comp_id] at e
    exact e
  have ho : smul ≫ₛ M.toBase = prod.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V z
    let g : Over.mk (z.snd.down.as ≫ Y.hom) ⟶ T.X := Over.homMk z.fst.down.as (Discrete.eq_of_hom z.iso.hom)
    let y : Over.mk (z.snd.down.as ≫ Y.hom) ⟶ Y := Over.homMk z.snd.down.as rfl
    exact (congrArg (· ≫ Y.hom) (ev V z g y rfl rfl)).trans (Over.w (g • y))
  exact ⟨smul, ho, ev⟩

set_option backward.isDefEq.respectTransparency false in
/-- The action on a scheme gives a strict group action on its stack,
with the original action on test points over every base map. -/
theorem schemeTargetAction {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] :
    let M : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
    ∃ a : DmStackGroupAction (G := T.X) M.X M.toBase,
      ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op V⟩)
        {k : V ⟶ S} (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left → z.snd.down.as = y.left →
        ((a.smul.app ⟨op V⟩).toFunctor.obj z).down.as = (g • y).left := by
  intro M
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
  obtain ⟨smul, ho, ev⟩ := schemeTargetActionMap T Y
  let unit := M.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[T.X]))
  have hu : unit ≫ₛ groupBase = Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ≫ₛ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change ((x.down.as ≫ Y.hom) ≫ (η[T.X]).left) ≫ T.X.hom = x.down.as ≫ Y.hom
    rw [Category.assoc, Over.w]
    exact Category.comp_id _
  let unitMap := schemeStackPullbackPair (f := groupBase) (g := M.toBase) _ _ hu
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
    have he := congrArg (fun j : StackInGroupoids.Hom prod.X (schemeStack S) =>
      ((j.app ⟨op V⟩).toFunctor.obj x.snd).down.as) ho
    exact (Discrete.eq_of_hom x.iso.hom).trans he.symm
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
  refine ⟨{
    smul := smul
    smul_over := ho
    unitMap := unitMap
    unitMap_fst := schemeStackPullbackPair_fst _ _ hu
    unitMap_snd := schemeStackPullbackPair_snd _ _ hu
    one_smul := ?_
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
    faceDrop_snd := schemeStackPullbackPair_snd _ _ hDrop }, ev⟩
  · apply strongTrans_eq_of_pt (P := yoneda.obj Y.left)
    intro V x
    let y : Over.mk (x.down.as ≫ Y.hom) ⟶ Y := Over.homMk x.down.as rfl
    exact (ev V ((unitMap.app ⟨op V⟩).toFunctor.obj x) 1 y rfl rfl).trans
      (congrArg Over.Hom.left (one_smul _ y))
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
  · apply strongTrans_eq_of_pt (P := yoneda.obj Y.left)
    intro V x
    let k := x.snd.down.as ≫ Y.hom
    let g : Over.mk k ⟶ T.X := Over.homMk x.fst.fst.down.as (Discrete.eq_of_hom x.iso.hom)
    let h : Over.mk k ⟶ T.X := Over.homMk x.fst.snd.down.as
      ((Discrete.eq_of_hom x.fst.iso.inv).trans (Discrete.eq_of_hom x.iso.hom))
    let y : Over.mk k ⟶ Y := Over.homMk x.snd.down.as rfl
    have e := ev V ((drop.app ⟨op V⟩).toFunctor.obj x) h y rfl rfl
    exact (ev V ((mulWhisker.app ⟨op V⟩).toFunctor.obj x) (g * h) y
      (groupSquareMultiplication_point T.X ⟨op V⟩ x.fst g h rfl rfl) rfl).trans
      ((congrArg Over.Hom.left (mul_smul g h y)).trans
        (ev V (((assoc ≫ₛ actWhisker).app ⟨op V⟩).toFunctor.obj x) g (h • y) rfl e).symm)

end HodgeAtoms

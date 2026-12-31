module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSq
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqFst
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqSnd
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqToS
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.groupToBase
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.overStackMap
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripDom
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripFst
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- The trivial action of a group object `G` over `S` on the stack of `S` itself:
the action is the projection `G ×_S h_S ⟶ h_S`, the unit section is `(η, id)`,
and the multiplication and associativity maps are induced by the group structure of `G`. -/
def trivialSchemeStackGroupAction {S : Scheme.{u}} {G : Over S} [GrpObj G] :
    DmStackGroupAction (S := S) (G := G) (schemeStack S)
      (𝟙 (schemeStack S).toSchPseudofunctor) := by
  let M : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let prod := Stack.groupSchemeActionProduct G M
  let groupBase : StackInGroupoids.Hom (schemeStack G.left) (schemeStack S) := groupToBase
  let sqBase : StackInGroupoids.Hom (gSq (G := G)) (schemeStack S) := gSqToS
  let sq₁ : StackInGroupoids.Hom (gSq (G := G)) (schemeStack G.left) := gSqFst
  let sq₂ : StackInGroupoids.Hom (gSq (G := G)) (schemeStack G.left) := gSqSnd
  let trip₁ : StackInGroupoids.Hom (tripDom (G := G) M.toBase) (gSq (G := G)) := tripFst M.toBase
  let trip₂ : StackInGroupoids.Hom (tripDom (G := G) M.toBase) M.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sqBase M.toBase
  let nested := twoFibreProductStack groupBase prod.toBase
  let nested₁ : StackInGroupoids.Hom nested (schemeStack G.left) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} groupBase prod.toBase
  let nested₂ : StackInGroupoids.Hom nested prod.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} groupBase prod.toBase
  let smul := Stack.groupSchemeActionProjectionPseudofunctor G M
  let mulStack := groupSquareMultiplication G
  have hCompare : overStackMap (fst G G) ≫ₛ groupBase =
      overStackMap (snd G G) ≫ₛ groupBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change (x.down.as ≫ (fst G G).left) ≫ G.hom =
      (x.down.as ≫ (snd G G).left) ≫ G.hom
    rw [Category.assoc, Category.assoc, Over.w (fst G G), Over.w (snd G G)]
  let compare : StackInGroupoids.Hom (overStack (G ⊗ G)) (gSq (G := G)) :=
    schemeStackPullbackPair (f := groupBase) (g := groupBase) _ _ hCompare
  have hMulBase : mulStack ≫ₛ groupBase = sqBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Over.w (groupSquarePoint G ⟨op V⟩ x ≫ μ[G])
  have hMul : (trip₁ ≫ₛ mulStack) ≫ₛ groupBase = trip₂ ≫ₛ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (Over.w (groupSquarePoint G ⟨op V⟩ x.fst ≫ μ[G])).trans (Discrete.eq_of_hom x.iso.hom)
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
  let mulWhisker : StackInGroupoids.Hom (tripDom (G := G) M.toBase) prod.X :=
    schemeStackPullbackPair (f := groupBase) (g := M.toBase) _ _ hMul
  let actWhisker : StackInGroupoids.Hom nested prod.X :=
    schemeStackPullbackPair (f := groupBase) (g := M.toBase) _ _ hAct
  let assoc : StackInGroupoids.Hom (tripDom (G := G) M.toBase) nested :=
    schemeStackPullbackPair (f := groupBase) (g := prod.toBase) _ _ hAssoc
  have hUnit : schemeStackMap ((Over.forget S).map η[G]) ≫ₛ groupToBase =
      𝟙 (schemeStack S).toSchPseudofunctor ≫ₛ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    have h1 : (Over.forget S).map η[G] ≫ G.hom = 𝟙 S := Over.w η[G]
    show (x.down.as ≫ (Over.forget S).map η[G]) ≫ G.hom = x.down.as
    rw [Category.assoc, h1]
    exact Category.comp_id _
  let unitMap : StackInGroupoids.Hom (schemeStack S) prod.X :=
    schemeStackPullbackPair (f := groupToBase) (g := M.toBase)
      (schemeStackMap ((Over.forget S).map η[G])) (𝟙 (schemeStack S).toSchPseudofunctor) hUnit
  refine {
    smul := smul
    smul_over := rfl
    unitMap := unitMap
    unitMap_fst := ?_
    unitMap_snd := schemeStackPullbackPair_snd _ _ hUnit
    one_smul := schemeStackPullbackPair_snd _ _ hUnit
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
  · show Pseudofunctor.StrongTrans.vcomp unitMap (actFst (G := G) M.toBase) =
      Pseudofunctor.StrongTrans.vcomp M.toBase (schemeStackMap ((Over.forget S).map η[G]))
    apply strongTrans_eq_of_pt (P := yoneda.obj G.left)
    intro V x
    rfl
  · show Pseudofunctor.StrongTrans.vcomp compare mulStack = overStackMap (μ[G])
    apply strongTrans_eq_of_pt (P := yoneda.obj G.left)
    intro V x
    let y := (compare.app ⟨op V⟩).toFunctor.obj x
    let a : Over.mk (y.fst.down.as ≫ G.hom) ⟶ G ⊗ G :=
      Over.homMk x.down.as (by
        change x.down.as ≫ (G ⊗ G).hom = (x.down.as ≫ (fst G G).left) ≫ G.hom
        rw [Category.assoc, Over.w (fst G G)])
    have h : groupSquarePoint G ⟨op V⟩ y = a := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (CartesianMonoidalCategory.lift_fst _ _).trans (Over.OverMorphism.ext rfl)
      · exact (CartesianMonoidalCategory.lift_snd _ _).trans (Over.OverMorphism.ext rfl)
    exact congrArg (fun k => (k ≫ μ[G]).left) h
  · have h : assoc ≫ₛ nested₂ = drop := schemeStackPullbackPair_snd _ _ hAssoc
    show Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp assoc
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} groupBase prod.toBase))
        (actFst (G := G) M.toBase) =
      Pseudofunctor.StrongTrans.vcomp (tripFst M.toBase) (gSqSnd (G := G))
    rw [h]
    exact schemeStackPullbackPair_fst _ _ hDrop
  · have h : assoc ≫ₛ nested₂ = drop := schemeStackPullbackPair_snd _ _ hAssoc
    show Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp assoc
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} groupBase prod.toBase))
        smul =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G)) M.toBase
    rw [h]
    exact schemeStackPullbackPair_snd _ _ hDrop
  · show Pseudofunctor.StrongTrans.vcomp mulWhisker smul =
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp assoc actWhisker) smul
    have e1 : Pseudofunctor.StrongTrans.vcomp mulWhisker smul = trip₂ :=
      schemeStackPullbackPair_snd _ _ hMul
    have e2 : Pseudofunctor.StrongTrans.vcomp actWhisker smul =
        Pseudofunctor.StrongTrans.vcomp nested₂ smul :=
      schemeStackPullbackPair_snd _ _ hAct
    have e3 : Pseudofunctor.StrongTrans.vcomp assoc nested₂ = drop :=
      schemeStackPullbackPair_snd _ _ hAssoc
    have e4 : Pseudofunctor.StrongTrans.vcomp drop smul = trip₂ :=
      schemeStackPullbackPair_snd _ _ hDrop
    calc Pseudofunctor.StrongTrans.vcomp mulWhisker smul = trip₂ := e1
      _ = Pseudofunctor.StrongTrans.vcomp drop smul := e4.symm
      _ = Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp assoc nested₂) smul :=
        congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k smul) e3.symm
      _ = Pseudofunctor.StrongTrans.vcomp assoc (Pseudofunctor.StrongTrans.vcomp nested₂ smul) :=
        Category.assoc (obj := StackInGroupoids.{u}) _ _ _
      _ = Pseudofunctor.StrongTrans.vcomp assoc (Pseudofunctor.StrongTrans.vcomp actWhisker smul) := by
        rw [← e2]
      _ = Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp assoc actWhisker) smul :=
        (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).symm

/-- For the trivial action on the stack of `S`, the action morphism of
`trivialSchemeStackGroupAction` is the projection `G ×_S h_S ⟶ h_S`. -/
theorem trivialSchemeStackGroupAction_smul_eq_proj {S : Scheme.{u}} {G : Over S} [GrpObj G] :
    (trivialSchemeStackGroupAction (S := S) (G := G)).smul =
      Stack.groupSchemeActionProjectionPseudofunctor G
        ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ := by
  rfl

end HodgeAtoms

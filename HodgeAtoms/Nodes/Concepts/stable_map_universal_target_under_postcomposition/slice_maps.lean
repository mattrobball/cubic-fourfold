module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open CartesianMonoidalCategory MonoidalCategory

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Pseudofunctor.StrongTrans.homCategory

namespace HodgeAtoms

universe u

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- Transparent shorthand for the curve stack of the strict slice action package. -/
noncomputable abbrev TwoFiberProductSliceCurve
    {S : Scheme.{u}} {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B) : StackOver S :=
  ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
    Pseudofunctor.StrongTrans.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩

/-- Transparent shorthand for the action product over the strict slice curve. -/
noncomputable abbrev TwoFiberProductSliceProduct
    {S : Scheme.{u}} {G : Over S}
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B) : StackOver S :=
  HodgeAtoms.Stack.groupSchemeActionProduct G (TwoFiberProductSliceCurve p_strict q)

/-- The action-product maps and coordinate formulas on the strict 2-fibre product. -/
structure TwoFiberProductSliceActionMaps
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase) where
  onProduct : StackInGroupoids.Hom
    (TwoFiberProductSliceProduct (G := G) p_strict q).X
    (HodgeAtoms.Stack.groupSchemeActionProduct G M).X
  onProduct_fst :
    Pseudofunctor.StrongTrans.vcomp onProduct (actFst (G := G) M.toBase) =
      actFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase
  onProduct_snd :
    Pseudofunctor.StrongTrans.vcomp onProduct
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
          (TwoFiberProductSliceCurve p_strict q))
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q)
  smul : StackInGroupoids.Hom
    (TwoFiberProductSliceProduct (G := G) p_strict q).X
    (HodgeAtoms.Stack.twoFibreProductStack p_strict q)
  smul_fst :
    Pseudofunctor.StrongTrans.vcomp smul
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) =
      Pseudofunctor.StrongTrans.vcomp onProduct aM.smul
  smul_snd :
    Pseudofunctor.StrongTrans.vcomp smul
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q) =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
          (TwoFiberProductSliceCurve p_strict q))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q)
  smul_over :
    Pseudofunctor.StrongTrans.vcomp smul (TwoFiberProductSliceCurve p_strict q).toBase =
      (TwoFiberProductSliceProduct (G := G) p_strict q).toBase
  unitMap : StackInGroupoids.Hom
    (HodgeAtoms.Stack.twoFibreProductStack p_strict q)
    (TwoFiberProductSliceProduct (G := G) p_strict q).X
  unitMap_fst :
    Pseudofunctor.StrongTrans.vcomp unitMap
      (actFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase) =
      Pseudofunctor.StrongTrans.vcomp
        (TwoFiberProductSliceCurve p_strict q).toBase
        (schemeStackMap ((Over.forget S).map (η[G])))
  unitMap_snd :
    Pseudofunctor.StrongTrans.vcomp unitMap
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
        (TwoFiberProductSliceCurve p_strict q)) =
      Pseudofunctor.StrongTrans.id
        (HodgeAtoms.Stack.twoFibreProductStack p_strict q).toSchPseudofunctor
  smul_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (TwoFiberProductSliceProduct (G := G) p_strict q).X.toSchPseudofunctor.obj V),
      ((smul.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProduct.app V).toFunctor.obj z)
  smul_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (TwoFiberProductSliceProduct (G := G) p_strict q).X.toSchPseudofunctor.obj V),
      ((smul.app V).toFunctor.obj z).snd = (z.snd).snd
  smul_iso : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (TwoFiberProductSliceProduct (G := G) p_strict q).X.toSchPseudofunctor.obj V),
      ∃ h : (p_strict.app V).toFunctor.obj ((smul.app V).toFunctor.obj z).fst =
          (p_strict.app V).toFunctor.obj
            (((HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
              (TwoFiberProductSliceCurve p_strict q)).app V).toFunctor.obj z).fst,
        ((smul.app V).toFunctor.obj z).iso.hom ≫
            eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c) (smul_snd_coord V z)) =
          eqToHom h ≫
            (((HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
              (TwoFiberProductSliceCurve p_strict q)).app V).toFunctor.obj z).iso.hom

/-- Base maps and projection laws on the strict 2-fibre product `twoFibreProductStack p_strict q`. -/
structure TwoFiberProductSliceBaseData
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase) where
  actionMaps : TwoFiberProductSliceActionMaps (S := S) (G := G) (M := M) (B := B) (C := C)
    p_strict q aM
  drop : StackInGroupoids.Hom
    (tripDom (G := G) (TwoFiberProductSliceCurve p_strict q).toBase)
    (TwoFiberProductSliceProduct (G := G) p_strict q).X
  drop_fst :
    Pseudofunctor.StrongTrans.vcomp drop
      (actFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase) =
      Pseudofunctor.StrongTrans.vcomp
        (tripFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase)
        (gSqSnd (G := G))
  drop_snd :
    Pseudofunctor.StrongTrans.vcomp drop
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
        (TwoFiberProductSliceCurve p_strict q)) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (gSqToS (G := G)) (TwoFiberProductSliceCurve p_strict q).toBase
  mulWhisker : StackInGroupoids.Hom
    (tripDom (G := G) (TwoFiberProductSliceCurve p_strict q).toBase)
    (TwoFiberProductSliceProduct (G := G) p_strict q).X
  mulWhisker_fst :
    Pseudofunctor.StrongTrans.vcomp mulWhisker
      (actFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase) =
      Pseudofunctor.StrongTrans.vcomp
        (tripFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase) aM.mulStack
  mulWhisker_snd :
    Pseudofunctor.StrongTrans.vcomp mulWhisker
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
        (TwoFiberProductSliceCurve p_strict q)) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (gSqToS (G := G)) (TwoFiberProductSliceCurve p_strict q).toBase
  actWhisker : StackInGroupoids.Hom
    (twoFibreProductStack (groupToBase (G := G))
      (TwoFiberProductSliceProduct (G := G) p_strict q).toBase)
    (TwoFiberProductSliceProduct (G := G) p_strict q).X
  actWhisker_fst :
    Pseudofunctor.StrongTrans.vcomp actWhisker
      (actFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase) =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (groupToBase (G := G))
        (TwoFiberProductSliceProduct (G := G) p_strict q).toBase
  actWhisker_snd :
    Pseudofunctor.StrongTrans.vcomp actWhisker
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
        (TwoFiberProductSliceCurve p_strict q)) =
      Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
          (TwoFiberProductSliceProduct (G := G) p_strict q).toBase) actionMaps.smul
  assoc : StackInGroupoids.Hom
    (tripDom (G := G) (TwoFiberProductSliceCurve p_strict q).toBase)
    (twoFibreProductStack (groupToBase (G := G))
      (TwoFiberProductSliceProduct (G := G) p_strict q).toBase)
  assoc_fst :
    Pseudofunctor.StrongTrans.vcomp assoc
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (groupToBase (G := G))
        (TwoFiberProductSliceProduct (G := G) p_strict q).toBase) =
      Pseudofunctor.StrongTrans.vcomp
        (tripFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase)
        (gSqFst (G := G))
  assoc_nested_snd :
    Pseudofunctor.StrongTrans.vcomp assoc
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
        (TwoFiberProductSliceProduct (G := G) p_strict q).toBase) = drop
  assoc_nested_fst :
    Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp assoc
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
          (TwoFiberProductSliceProduct (G := G) p_strict q).toBase))
      (actFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase) =
      Pseudofunctor.StrongTrans.vcomp
        (tripFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase)
        (gSqSnd (G := G))
  assoc_nested_snd_proj :
    Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp assoc
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
          (TwoFiberProductSliceProduct (G := G) p_strict q).toBase))
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
        (TwoFiberProductSliceCurve p_strict q)) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (gSqToS (G := G)) (TwoFiberProductSliceCurve p_strict q).toBase
  k3 : StackInGroupoids.Hom
    (tripDom (G := G) (TwoFiberProductSliceCurve p_strict q).toBase)
    (tripDom (G := G) M.toBase)
  k3_fst :
    Pseudofunctor.StrongTrans.vcomp k3 (tripFst (G := G) M.toBase) =
      tripFst (G := G) (TwoFiberProductSliceCurve p_strict q).toBase
  k3_snd :
    Pseudofunctor.StrongTrans.vcomp k3
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) M.toBase) =
      Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (gSqToS (G := G)) (TwoFiberProductSliceCurve p_strict q).toBase)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q)

/-- Build the action-product maps and coordinate formulas on the strict 2-fibre product. -/
noncomputable def twoFiberProductSliceActionMaps
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) :
    TwoFiberProductSliceActionMaps (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM := by
  classical
  have cassoc : ∀ {A B D E : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
      (c : StackInGroupoids.Hom D E),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{u}) a b c
  let U_s := HodgeAtoms.Stack.twoFibreProductStack p_strict q
  let π_s : StackInGroupoids.Hom U_s M.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q
  let ρ_s : StackInGroupoids.Hom U_s C :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q
  let curve_s : StackOver S := ⟨U_s, π_s ≫ₛ M.toBase⟩
  let prod_s := HodgeAtoms.Stack.groupSchemeActionProduct G curve_s
  let pr_s : StackInGroupoids.Hom prod_s.X U_s :=
    HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G curve_s
  let prod_M := HodgeAtoms.Stack.groupSchemeActionProduct G M
  let pr_M : StackInGroupoids.Hom prod_M.X M.X :=
    HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M
  -- The strict map `id_G × π_s : G ×_S U_s ⟶ G ×_S M`.
  have hOnProdBase : actFst (G := G) curve_s.toBase ≫ₛ groupToBase (G := G) =
      (pr_s ≫ₛ π_s) ≫ₛ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := M.toBase)
      (actFst (G := G) curve_s.toBase) (pr_s ≫ₛ π_s) hOnProdBase
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase :=
    schemeStackPullbackPair_fst _ _ hOnProdBase
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s :=
    schemeStackPullbackPair_snd _ _ hOnProdBase
  -- The candidate action morphism on `U_s`.
  let a : StackInGroupoids.Hom prod_s.X M.X := onProd_π ≫ₛ aM.smul
  let b : StackInGroupoids.Hom prod_s.X C := pr_s ≫ₛ ρ_s
  have h_ab : a ≫ₛ p_strict = pr_s ≫ₛ (π_s ≫ₛ p_strict) := by
    calc
      a ≫ₛ p_strict = onProd_π ≫ₛ (aM.smul ≫ₛ p_strict) := by
        change (onProd_π ≫ₛ aM.smul) ≫ₛ p_strict = _
        simp only [cassoc]
      _ = onProd_π ≫ₛ (pr_M ≫ₛ p_strict) := by rw [hp_inv]
      _ = (onProd_π ≫ₛ pr_M) ≫ₛ p_strict := by simp only [cassoc]
      _ = (pr_s ≫ₛ π_s) ≫ₛ p_strict := by rw [onProd_π_snd]
      _ = pr_s ≫ₛ (π_s ≫ₛ p_strict) := by simp only [cassoc]
  let e2 := Bicategory.whiskerLeftIso pr_s
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p_strict q)
  let e3 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      (pr_s ≫ₛ (ρ_s ≫ₛ q)) ((pr_s ≫ₛ ρ_s) ≫ₛ q) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      _ _ (Category.assoc (obj := StackInGroupoids.{u}) pr_s ρ_s q).symm
  let e23 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      (pr_s ≫ₛ (π_s ≫ₛ p_strict)) ((pr_s ≫ₛ ρ_s) ≫ₛ q) :=
    @Iso.trans _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      _ _ _ e2 e3
  let e1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      (a ≫ₛ p_strict) (pr_s ≫ₛ (π_s ≫ₛ p_strict)) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      _ _ h_ab
  let e_smul : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      (a ≫ₛ p_strict) (b ≫ₛ q) :=
    @Iso.trans _ (Pseudofunctor.StrongTrans.homCategory
      (F := prod_s.X.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      _ _ _ e1 e23
  let smul_s : StackInGroupoids.Hom prod_s.X U_s :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p_strict q a b e_smul
  have smul_s_fst : smul_s ≫ₛ π_s = a :=
    twoFiberProduct_lift_comp_fst_eq a b e_smul
  have smul_s_snd : smul_s ≫ₛ ρ_s = b :=
    twoFiberProduct_lift_comp_snd_eq a b e_smul
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := by
    calc
      smul_s ≫ₛ curve_s.toBase
        = smul_s ≫ₛ (π_s ≫ₛ M.toBase) := rfl
      _ = (smul_s ≫ₛ π_s) ≫ₛ M.toBase := by simp only [cassoc]
      _ = a ≫ₛ M.toBase := by rw [smul_s_fst]
      _ = (onProd_π ≫ₛ aM.smul) ≫ₛ M.toBase := rfl
      _ = onProd_π ≫ₛ (aM.smul ≫ₛ M.toBase) := by simp only [cassoc]
      _ = onProd_π ≫ₛ prod_M.toBase := by rw [aM.smul_over]
      _ = onProd_π ≫ₛ (pr_M ≫ₛ M.toBase) := rfl
      _ = (onProd_π ≫ₛ pr_M) ≫ₛ M.toBase := (by simp only [cassoc])
      _ = (pr_s ≫ₛ π_s) ≫ₛ M.toBase := by rw [onProd_π_snd]
      _ = pr_s ≫ₛ (π_s ≫ₛ M.toBase) := by simp only [cassoc]
      _ = pr_s ≫ₛ curve_s.toBase := rfl
      _ = prod_s.toBase := rfl
  -- The unit section on `U_s`.
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have hUnit : unit₁ ≫ₛ groupToBase (G := G) =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ curve_s.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change (((curve_s.toBase.app (.mk (op V))).toFunctor.obj x).down.as ≫
      (η[G]).left) ≫ G.hom =
      ((curve_s.toBase.app (.mk (op V))).toFunctor.obj x).down.as
    rw [Category.assoc, Over.w (η[G])]
    exact Category.comp_id _
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := curve_s.toBase)
      unit₁ (Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor) hUnit
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ :=
    schemeStackPullbackPair_fst _ _ hUnit
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor :=
    schemeStackPullbackPair_snd _ _ hUnit
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) := by
    intro V z
    have h : ((smul_s ≫ₛ π_s).app V).toFunctor.obj z = (a.app V).toFunctor.obj z :=
      Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) smul_s_fst) z
    exact h
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd =
        ((pr_s.app V).toFunctor.obj z).snd := by
    intro V z
    have h : ((smul_s ≫ₛ ρ_s).app V).toFunctor.obj z = (b.app V).toFunctor.obj z :=
      Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) smul_s_snd) z
    exact h
  have smul_s_iso : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        eqToHom (Functor.congr_obj
          (congrArg (fun t => (t.app V).toFunctor) h_ab) z) ≫
        ((pr_s.app V).toFunctor.obj z).iso.hom := by
    intro V z
    change (TauCeti.Stack.twoFiberProduct.liftIso p_strict q a b e_smul V z).hom = _
    rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
    dsimp only [e_smul, e1, e23, e2, e3]
    simp only [Iso.trans_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.eqToIso.hom,
      Pseudofunctor.StrongTrans.eqToHom_as_app,
      CategoryTheory.Cat.eqToHom_app]
    rw [Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    rw [CategoryTheory.Cat.whiskerLeft_app]
    rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    change eqToHom _ ≫ ((pr_s.app V).toFunctor.obj z).iso.hom ≫ eqToHom _ = _
    congr 1
    simp only [CategoryTheory.eqToHom_refl, Category.comp_id]
  exact
    { onProduct := onProd_π
      onProduct_fst := onProd_π_fst
      onProduct_snd := onProd_π_snd
      smul := smul_s
      smul_fst := smul_s_fst
      smul_snd := smul_s_snd
      smul_over := hsmulOver
      unitMap := unitMap_s
      unitMap_fst := ufst
      unitMap_snd := usnd
      smul_fst_coord := smul_s_fst_coord
      smul_snd_coord := fun V z => smul_s_snd_coord V z
      smul_iso := fun V z => by
        refine ⟨Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) h_ab) z, ?_⟩
        rw [smul_s_iso V z]
        have eY : (congrArg (fun c => (q.app V).toFunctor.obj c) (smul_s_snd_coord V z)) =
            rfl := proof_irrel _ _
        rw [eY, eqToHom_refl, Category.comp_id] }

/-- Build the base maps on the strict 2-fibre product. -/
noncomputable def twoFiberProductSliceBaseData
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) :
    TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM := by
  classical
  have cassoc : ∀ {A B D E : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
      (c : StackInGroupoids.Hom D E),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{u}) a b c
  let U_s := HodgeAtoms.Stack.twoFibreProductStack p_strict q
  let π_s : StackInGroupoids.Hom U_s M.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q
  let ρ_s : StackInGroupoids.Hom U_s C :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q
  let curve_s : StackOver S := ⟨U_s, π_s ≫ₛ M.toBase⟩
  let prod_s := HodgeAtoms.Stack.groupSchemeActionProduct G curve_s
  let pr_s : StackInGroupoids.Hom prod_s.X U_s :=
    HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G curve_s
  let prod_M := HodgeAtoms.Stack.groupSchemeActionProduct G M
  let pr_M : StackInGroupoids.Hom prod_M.X M.X :=
    HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M
  let AM := twoFiberProductSliceActionMaps (S := S) (G := G) (M := M) (B := B) (C := C)
    p_strict q aM hp_inv
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := AM.onProduct
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := AM.smul
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := AM.smul_over
  -- The triple and nested products for `U_s`.
  let sq₁ : StackInGroupoids.Hom (gSq (G := G)) (schemeStack G.left) := gSqFst (G := G)
  let sq₂ : StackInGroupoids.Hom (gSq (G := G)) (schemeStack G.left) := gSqSnd (G := G)
  let tripDom_s := tripDom (G := G) curve_s.toBase
  let trip₁ : StackInGroupoids.Hom tripDom_s (gSq (G := G)) := tripFst (G := G) curve_s.toBase
  let trip₂ : StackInGroupoids.Hom tripDom_s U_s :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) curve_s.toBase
  let nested_s := twoFibreProductStack (groupToBase (G := G)) prod_s.toBase
  let nested₁_s : StackInGroupoids.Hom nested_s (schemeStack G.left) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (groupToBase (G := G)) prod_s.toBase
  let nested₂_s : StackInGroupoids.Hom nested_s prod_s.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G)) prod_s.toBase
  have hMulBase : aM.mulStack ≫ₛ groupToBase (G := G) = gSqToS (G := G) :=
    aM.mulStack_over
  have hMul : (trip₁ ≫ₛ aM.mulStack) ≫ₛ groupToBase (G := G) =
      trip₂ ≫ₛ curve_s.toBase := by
    refine (cassoc trip₁ aM.mulStack (groupToBase (G := G))).trans ?_
    refine (congrArg (trip₁ ≫ₛ ·) hMulBase).trans ?_
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hDrop : (trip₁ ≫ₛ sq₂) ≫ₛ groupToBase (G := G) =
      trip₂ ≫ₛ curve_s.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (Discrete.eq_of_hom x.fst.iso.inv).trans (Discrete.eq_of_hom x.iso.hom)
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := curve_s.toBase)
      (trip₁ ≫ₛ sq₂) trip₂ hDrop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ :=
    schemeStackPullbackPair_fst _ _ hDrop
  have dsnd : drop_s ≫ₛ pr_s = trip₂ :=
    schemeStackPullbackPair_snd _ _ hDrop
  have hAssoc : (trip₁ ≫ₛ sq₁) ≫ₛ groupToBase (G := G) =
      drop_s ≫ₛ prod_s.toBase := by
    have h1 : drop_s ≫ₛ prod_s.toBase = trip₂ ≫ₛ curve_s.toBase :=
      (cassoc drop_s pr_s curve_s.toBase).symm.trans
        (congrArg (· ≫ₛ curve_s.toBase) dsnd)
    refine Eq.trans ?_ h1.symm
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := curve_s.toBase)
      (trip₁ ≫ₛ aM.mulStack) trip₂ hMul
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ aM.mulStack :=
    schemeStackPullbackPair_fst _ _ hMul
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ :=
    schemeStackPullbackPair_snd _ _ hMul
  have hAct : nested₁_s ≫ₛ groupToBase (G := G) =
      (nested₂_s ≫ₛ smul_s) ≫ₛ curve_s.toBase := by
    have h : nested₁_s ≫ₛ groupToBase (G := G) = nested₂_s ≫ₛ prod_s.toBase := by
      apply strongTrans_eq_of_pt (P := yoneda.obj S)
      intro V x
      exact Discrete.eq_of_hom x.iso.hom
    exact h.trans
      ((congrArg (nested₂_s ≫ₛ ·) hsmulOver).symm.trans (by simp only [cassoc]))
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := curve_s.toBase)
      nested₁_s (nested₂_s ≫ₛ smul_s) hAct
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s :=
    schemeStackPullbackPair_fst _ _ hAct
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s :=
    schemeStackPullbackPair_snd _ _ hAct
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := prod_s.toBase)
      (trip₁ ≫ₛ sq₁) drop_s hAssoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ :=
    schemeStackPullbackPair_fst _ _ hAssoc
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s :=
    schemeStackPullbackPair_snd _ _ hAssoc
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := by
    rw [asnd, dfst]
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := by
    rw [asnd, dsnd]
  -- The comparison map `id_G × id_G × π_s` on triple products.
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M :=
    schemeStackPullbackPair (f := gSqToS (G := G)) (g := M.toBase)
      trip₁ (trip₂ ≫ₛ π_s)
      (by
        apply strongTrans_eq_of_pt (P := yoneda.obj S)
        intro V x
        exact Discrete.eq_of_hom x.iso.hom)
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ :=
    schemeStackPullbackPair_fst _ _ _
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s :=
    schemeStackPullbackPair_snd _ _ _
  exact
    { actionMaps := AM
      drop := drop_s
      drop_fst := dfst
      drop_snd := dsnd
      mulWhisker := mulWhisker_s
      mulWhisker_fst := mfst
      mulWhisker_snd := msnd
      actWhisker := actWhisker_s
      actWhisker_fst := wfst
      actWhisker_snd := wsnd
      assoc := assoc_s
      assoc_fst := afst
      assoc_nested_snd := asnd
      assoc_nested_fst := assfst
      assoc_nested_snd_proj := asssnd
      k3 := k3
      k3_fst := k3fst
      k3_snd := k3snd }

end HodgeAtoms

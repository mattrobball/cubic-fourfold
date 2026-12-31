module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.slice_maps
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

/-- Action data constructed on the strict 2-fibre product `twoFibreProductStack p_strict q`. -/
structure TwoFiberProductSliceActionPackage
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) where
  action : HodgeAtoms.DmStackGroupAction (G := G)
    (HodgeAtoms.Stack.twoFibreProductStack p_strict q)
    (Pseudofunctor.StrongTrans.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase)
  projection : HodgeAtoms.EquivariantDmStackMorphism
    (HodgeAtoms.Stack.twoFibreProductStack p_strict q) M.X
    (Pseudofunctor.StrongTrans.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase)
    M.toBase
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q)
    action aM
  smul_snd : Pseudofunctor.StrongTrans.vcomp action.smul
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q) =
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q)
  smul_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩).X.toSchPseudofunctor.obj V),
      (((action.smul.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((projection.onProduct.app V).toFunctor.obj z))
  smul_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩).X.toSchPseudofunctor.obj V),
      (((action.smul.app V).toFunctor.obj z).snd = (z.snd).snd)
  smul_iso : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩).X.toSchPseudofunctor.obj V),
      ∃ h : (p_strict.app V).toFunctor.obj ((action.smul.app V).toFunctor.obj z).fst =
          (p_strict.app V).toFunctor.obj
            (((HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
              ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
                Pseudofunctor.StrongTrans.vcomp
                  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩).app V).toFunctor.obj z).fst,
        ((action.smul.app V).toFunctor.obj z).iso.hom ≫
            eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c) (smul_snd_coord V z)) =
          eqToHom h ≫
            (((HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
              ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
                Pseudofunctor.StrongTrans.vcomp
                  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩).app V).toFunctor.obj z).iso.hom
  /-- The rebracketing followed by the second projection is the faceDrop map. -/
  assoc_snd :
    Pseudofunctor.StrongTrans.vcomp action.assoc
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
        (HodgeAtoms.Stack.groupSchemeActionProduct G
          ⟨HodgeAtoms.Stack.twoFibreProductStack p_strict q,
            Pseudofunctor.StrongTrans.vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) M.toBase⟩).toBase) =
      action.faceDrop


theorem twoFiberProductSlice_hunit_onProd
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    Base.actionMaps.unitMap ≫ₛ Base.actionMaps.onProduct =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q ≫ₛ aM.unitMap := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have hunit_onProd : unitMap_s ≫ₛ onProd_π = π_s ≫ₛ aM.unitMap := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := M.X) (toBase := M.toBase) (G := G)
    · calc
        (unitMap_s ≫ₛ onProd_π) ≫ₛ actFst (G := G) M.toBase
          = unitMap_s ≫ₛ (onProd_π ≫ₛ actFst (G := G) M.toBase) := by simp only [cassoc]
        _ = unitMap_s ≫ₛ actFst (G := G) curve_s.toBase := by rw [onProd_π_fst]
        _ = unit₁ := ufst
        _ = (π_s ≫ₛ M.toBase) ≫ₛ schemeStackMap ((Over.forget S).map (η[G])) := rfl
        _ = π_s ≫ₛ (M.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))) :=
            by simp only [cassoc]
        _ = π_s ≫ₛ (aM.unitMap ≫ₛ actFst (G := G) M.toBase) := by
            rw [aM.unitMap_fst]
        _ = (π_s ≫ₛ aM.unitMap) ≫ₛ actFst (G := G) M.toBase := (by simp only [cassoc])
    · calc
        (unitMap_s ≫ₛ onProd_π) ≫ₛ pr_M
          = unitMap_s ≫ₛ (onProd_π ≫ₛ pr_M) := by simp only [cassoc]
        _ = unitMap_s ≫ₛ (pr_s ≫ₛ π_s) := by rw [onProd_π_snd]
        _ = (unitMap_s ≫ₛ pr_s) ≫ₛ π_s := by simp only [cassoc]
        _ = Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ π_s := by rw [usnd]
        _ = π_s := Category.id_comp (obj := StackInGroupoids.{u}) π_s
        _ = π_s ≫ₛ (aM.unitMap ≫ₛ pr_M) := by
            rw [aM.unitMap_snd]
            exact (comp_id_s π_s).symm
        _ = (π_s ≫ₛ aM.unitMap) ≫ₛ pr_M := (by simp only [cassoc])
  exact hunit_onProd

theorem twoFiberProductSlice_hmk
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    Base.mulWhisker ≫ₛ Base.actionMaps.onProduct =
      Base.k3 ≫ₛ aM.mulWhisker := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have hmk : mulWhisker_s ≫ₛ onProd_π = k3 ≫ₛ aM.mulWhisker := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := M.X) (toBase := M.toBase) (G := G)
    · calc
        (mulWhisker_s ≫ₛ onProd_π) ≫ₛ actFst (G := G) M.toBase
          = mulWhisker_s ≫ₛ (onProd_π ≫ₛ actFst (G := G) M.toBase) := by simp only [cassoc]
        _ = mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase := by rw [onProd_π_fst]
        _ = trip₁ ≫ₛ aM.mulStack := mfst
        _ = (k3 ≫ₛ tripFst (G := G) M.toBase) ≫ₛ aM.mulStack := by rw [k3fst]
        _ = k3 ≫ₛ (tripFst (G := G) M.toBase ≫ₛ aM.mulStack) := by simp only [cassoc]
        _ = k3 ≫ₛ (aM.mulWhisker ≫ₛ actFst (G := G) M.toBase) := by
            rw [aM.mulWhisker_fst]
        _ = (k3 ≫ₛ aM.mulWhisker) ≫ₛ actFst (G := G) M.toBase := (by simp only [cassoc])
    · calc
        (mulWhisker_s ≫ₛ onProd_π) ≫ₛ pr_M
          = mulWhisker_s ≫ₛ (onProd_π ≫ₛ pr_M) := by simp only [cassoc]
        _ = mulWhisker_s ≫ₛ (pr_s ≫ₛ π_s) := by rw [onProd_π_snd]
        _ = (mulWhisker_s ≫ₛ pr_s) ≫ₛ π_s := by simp only [cassoc]
        _ = trip₂ ≫ₛ π_s := by rw [msnd]
        _ = k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (gSqToS (G := G)) M.toBase := k3snd.symm
        _ = k3 ≫ₛ (aM.mulWhisker ≫ₛ pr_M) := by rw [aM.mulWhisker_snd]
        _ = (k3 ≫ₛ aM.mulWhisker) ≫ₛ pr_M := (by simp only [cassoc])
  exact hmk

theorem twoFiberProductSlice_hnk
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    (Base.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
        (TwoFiberProductSliceProduct (G := G) p_strict q).toBase) ≫ₛ
        Base.actionMaps.onProduct =
      Base.k3 ≫ₛ (aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (groupToBase (G := G)) (HodgeAtoms.Stack.groupSchemeActionProduct G M).toBase) := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have hnk : (assoc_s ≫ₛ nested₂_s) ≫ₛ onProd_π =
      k3 ≫ₛ (aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (groupToBase (G := G)) prod_M.toBase) := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := M.X) (toBase := M.toBase) (G := G)
    · calc
        ((assoc_s ≫ₛ nested₂_s) ≫ₛ onProd_π) ≫ₛ actFst (G := G) M.toBase
          = (assoc_s ≫ₛ nested₂_s) ≫ₛ (onProd_π ≫ₛ actFst (G := G) M.toBase) :=
            by simp only [cassoc]
        _ = (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase := by
            rw [onProd_π_fst]
        _ = drop_s ≫ₛ actFst (G := G) curve_s.toBase := by rw [asnd]
        _ = trip₁ ≫ₛ sq₂ := dfst
        _ = (k3 ≫ₛ tripFst (G := G) M.toBase) ≫ₛ gSqSnd (G := G) := by rw [k3fst]
        _ = k3 ≫ₛ (tripFst (G := G) M.toBase ≫ₛ gSqSnd (G := G)) := by simp only [cassoc]
        _ = k3 ≫ₛ ((aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (groupToBase (G := G)) prod_M.toBase) ≫ₛ actFst (G := G) M.toBase) := by
            rw [aM.assoc_snd_fst]
        _ = (k3 ≫ₛ (aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (groupToBase (G := G)) prod_M.toBase)) ≫ₛ actFst (G := G) M.toBase :=
            (by simp only [cassoc])
    · calc
        ((assoc_s ≫ₛ nested₂_s) ≫ₛ onProd_π) ≫ₛ pr_M
          = (assoc_s ≫ₛ nested₂_s) ≫ₛ (onProd_π ≫ₛ pr_M) := by simp only [cassoc]
        _ = (assoc_s ≫ₛ nested₂_s) ≫ₛ (pr_s ≫ₛ π_s) := by rw [onProd_π_snd]
        _ = ((assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s) ≫ₛ π_s := by simp only [cassoc]
        _ = trip₂ ≫ₛ π_s := by rw [asssnd]
        _ = k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (gSqToS (G := G)) M.toBase := k3snd.symm
        _ = k3 ≫ₛ ((aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (groupToBase (G := G)) prod_M.toBase) ≫ₛ pr_M) := by
            rw [aM.assoc_snd_snd]
        _ = (k3 ≫ₛ (aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (groupToBase (G := G)) prod_M.toBase)) ≫ₛ pr_M :=
            (by simp only [cassoc])
  exact hnk

theorem twoFiberProductSlice_hwk
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    (Base.assoc ≫ₛ Base.actWhisker) ≫ₛ Base.actionMaps.onProduct =
      Base.k3 ≫ₛ (aM.assoc ≫ₛ aM.actWhisker) := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have hnk := twoFiberProductSlice_hnk (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  have hwk : (assoc_s ≫ₛ actWhisker_s) ≫ₛ onProd_π =
      k3 ≫ₛ (aM.assoc ≫ₛ aM.actWhisker) := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := M.X) (toBase := M.toBase) (G := G)
    · calc
        ((assoc_s ≫ₛ actWhisker_s) ≫ₛ onProd_π) ≫ₛ actFst (G := G) M.toBase
          = (assoc_s ≫ₛ actWhisker_s) ≫ₛ (onProd_π ≫ₛ actFst (G := G) M.toBase) :=
            by simp only [cassoc]
        _ = (assoc_s ≫ₛ actWhisker_s) ≫ₛ actFst (G := G) curve_s.toBase := by
            rw [onProd_π_fst]
        _ = assoc_s ≫ₛ (actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase) := by simp only [cassoc]
        _ = assoc_s ≫ₛ nested₁_s := by rw [wfst]
        _ = trip₁ ≫ₛ sq₁ := afst
        _ = (k3 ≫ₛ tripFst (G := G) M.toBase) ≫ₛ gSqFst (G := G) := by rw [k3fst]
        _ = k3 ≫ₛ (tripFst (G := G) M.toBase ≫ₛ gSqFst (G := G)) := by simp only [cassoc]
        _ = k3 ≫ₛ ((aM.assoc ≫ₛ aM.actWhisker) ≫ₛ actFst (G := G) M.toBase) := by
            rw [← aM.assoc_fst]
            simp only [cassoc]
            rw [aM.actWhisker_fst]
        _ = (k3 ≫ₛ (aM.assoc ≫ₛ aM.actWhisker)) ≫ₛ actFst (G := G) M.toBase :=
            (by simp only [cassoc])
    · calc
        ((assoc_s ≫ₛ actWhisker_s) ≫ₛ onProd_π) ≫ₛ pr_M
          = (assoc_s ≫ₛ actWhisker_s) ≫ₛ (onProd_π ≫ₛ pr_M) := by simp only [cassoc]
        _ = (assoc_s ≫ₛ actWhisker_s) ≫ₛ (pr_s ≫ₛ π_s) := by rw [onProd_π_snd]
        _ = ((assoc_s ≫ₛ actWhisker_s) ≫ₛ pr_s) ≫ₛ π_s := by simp only [cassoc]
        _ = (assoc_s ≫ₛ (actWhisker_s ≫ₛ pr_s)) ≫ₛ π_s := by
            rw [show (assoc_s ≫ₛ actWhisker_s) ≫ₛ pr_s =
              assoc_s ≫ₛ (actWhisker_s ≫ₛ pr_s) from by simp only [cassoc]]
        _ = (assoc_s ≫ₛ (nested₂_s ≫ₛ smul_s)) ≫ₛ π_s := by rw [wsnd]
        _ = ((assoc_s ≫ₛ nested₂_s) ≫ₛ smul_s) ≫ₛ π_s := by
            rw [show assoc_s ≫ₛ (nested₂_s ≫ₛ smul_s) =
              (assoc_s ≫ₛ nested₂_s) ≫ₛ smul_s from (by simp only [cassoc])]
        _ = (assoc_s ≫ₛ nested₂_s) ≫ₛ (smul_s ≫ₛ π_s) := by
            rw [show (((assoc_s ≫ₛ nested₂_s) ≫ₛ smul_s) ≫ₛ π_s) =
              (assoc_s ≫ₛ nested₂_s) ≫ₛ (smul_s ≫ₛ π_s) from by simp only [cassoc]]
        _ = (assoc_s ≫ₛ nested₂_s) ≫ₛ (onProd_π ≫ₛ aM.smul) := by
            rw [show smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul from smul_s_fst]
        _ = ((assoc_s ≫ₛ nested₂_s) ≫ₛ onProd_π) ≫ₛ aM.smul := by
            rw [show ((assoc_s ≫ₛ nested₂_s) ≫ₛ (onProd_π ≫ₛ aM.smul)) =
              ((assoc_s ≫ₛ nested₂_s) ≫ₛ onProd_π) ≫ₛ aM.smul from (by simp only [cassoc])]
        _ = (k3 ≫ₛ (aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (groupToBase (G := G)) prod_M.toBase)) ≫ₛ aM.smul := by rw [hnk]
        _ = k3 ≫ₛ ((aM.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (groupToBase (G := G)) prod_M.toBase) ≫ₛ aM.smul) := by simp only [cassoc]
        _ = k3 ≫ₛ (aM.assoc ≫ₛ
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
                (groupToBase (G := G)) prod_M.toBase ≫ₛ aM.smul)) := by simp only [cassoc]
        _ = k3 ≫ₛ (aM.assoc ≫ₛ (aM.actWhisker ≫ₛ pr_M)) := by rw [aM.actWhisker_snd]
        _ = k3 ≫ₛ ((aM.assoc ≫ₛ aM.actWhisker) ≫ₛ pr_M) := by simp only [cassoc]
        _ = (k3 ≫ₛ (aM.assoc ≫ₛ aM.actWhisker)) ≫ₛ pr_M := (by simp only [cassoc])
  exact hwk

theorem twoFiberProductSlice_one_smul
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    Base.actionMaps.unitMap ≫ₛ Base.actionMaps.smul =
      Pseudofunctor.StrongTrans.id
        (HodgeAtoms.Stack.twoFibreProductStack p_strict q).toSchPseudofunctor := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have hunit_onProd := twoFiberProductSlice_hunit_onProd (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  have h_one_smul : unitMap_s ≫ₛ smul_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := by
    apply twoFiberProduct_hom_ext
    · change (unitMap_s ≫ₛ smul_s) ≫ₛ π_s =
        Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ π_s
      calc
        (unitMap_s ≫ₛ smul_s) ≫ₛ π_s
            = unitMap_s ≫ₛ (smul_s ≫ₛ π_s) := cassoc _ _ _
        _ = unitMap_s ≫ₛ (onProd_π ≫ₛ aM.smul) := by rw [smul_s_fst]
        _ = (unitMap_s ≫ₛ onProd_π) ≫ₛ aM.smul := (cassoc _ _ _).symm
        _ = (π_s ≫ₛ aM.unitMap) ≫ₛ aM.smul := by rw [hunit_onProd]
        _ = π_s ≫ₛ (aM.unitMap ≫ₛ aM.smul) := cassoc _ _ _
        _ = π_s ≫ₛ Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor := by rw [aM.one_smul]
        _ = π_s := by rw [comp_id_s]
        _ = Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ π_s :=
            (id_comp_s π_s).symm
    · change (unitMap_s ≫ₛ smul_s) ≫ₛ ρ_s =
        Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ ρ_s
      calc
        (unitMap_s ≫ₛ smul_s) ≫ₛ ρ_s
            = unitMap_s ≫ₛ (smul_s ≫ₛ ρ_s) := cassoc _ _ _
        _ = unitMap_s ≫ₛ (pr_s ≫ₛ ρ_s) := by rw [smul_s_snd]
        _ = (unitMap_s ≫ₛ pr_s) ≫ₛ ρ_s := (cassoc _ _ _).symm
        _ = Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ ρ_s := by rw [usnd]
    · intro V k
      rcases k with ⟨kf, ks, ki⟩
      let w := (unitMap_s.app V).toFunctor.obj ⟨kf, ks, ki⟩
      show HEq ((smul_s.app V).toFunctor.obj w).iso.hom _
      have iso_hom_heq : ∀ {x y : U_s.toSchPseudofunctor.obj V}
          (h : x = y), HEq x.iso.hom y.iso.hom := by
        intro x y h
        cases h
        exact HEq.refl _
      have hpr_w : (pr_s.app V).toFunctor.obj w = ⟨kf, ks, ki⟩ := by
        have h := congrArg (fun t => (t.app V).toFunctor) usnd
        exact Functor.congr_obj h ⟨kf, ks, ki⟩
      let m := ((smul_s.app V).toFunctor.obj w).iso.hom
      let n := ((pr_s.app V).toFunctor.obj w).iso.hom
      let hW := Exists.choose (Base.actionMaps.smul_iso V w)
      let eW := congrArg (fun c => (q.app V).toFunctor.obj c)
        (Base.actionMaps.smul_snd_coord V w)
      have hSpec := Exists.choose_spec (Base.actionMaps.smul_iso V w)
      have hm : eqToHom hW.symm ≫ m ≫ eqToHom eW = n := by
        rw [hSpec, ← Category.assoc, eqToHom_trans,
          show hW.symm.trans hW = rfl from proof_irrel _ _, eqToHom_refl,
          Category.id_comp]
      have hmn : HEq m n := twoFiberProduct_heq_of_eqToHom_comp hW.symm eW hm
      have hnk : HEq n ki.hom := iso_hom_heq hpr_w
      exact hmn.trans hnk
  exact h_one_smul

theorem twoFiberProductSlice_mul_smul_fst
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    ((Base.mulWhisker ≫ₛ Base.actionMaps.smul) ≫ₛ
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) =
      (((Base.assoc ≫ₛ Base.actWhisker) ≫ₛ Base.actionMaps.smul) ≫ₛ
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q) := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have hmk := twoFiberProductSlice_hmk (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  have hwk := twoFiberProductSlice_hwk (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  change (mulWhisker_s ≫ₛ smul_s) ≫ₛ π_s =
    ((assoc_s ≫ₛ actWhisker_s) ≫ₛ smul_s) ≫ₛ π_s
  calc (mulWhisker_s ≫ₛ smul_s) ≫ₛ π_s
      = mulWhisker_s ≫ₛ (smul_s ≫ₛ π_s) := cassoc _ _ _
    _ = mulWhisker_s ≫ₛ (onProd_π ≫ₛ aM.smul) := by rw [smul_s_fst]
    _ = (mulWhisker_s ≫ₛ onProd_π) ≫ₛ aM.smul := (cassoc _ _ _).symm
    _ = (k3 ≫ₛ aM.mulWhisker) ≫ₛ aM.smul := by rw [hmk]
    _ = k3 ≫ₛ (aM.mulWhisker ≫ₛ aM.smul) := cassoc _ _ _
    _ = k3 ≫ₛ ((aM.assoc ≫ₛ aM.actWhisker) ≫ₛ aM.smul) := by rw [aM.mul_smul]
    _ = (k3 ≫ₛ (aM.assoc ≫ₛ aM.actWhisker)) ≫ₛ aM.smul := (cassoc _ _ _).symm
    _ = ((assoc_s ≫ₛ actWhisker_s) ≫ₛ onProd_π) ≫ₛ aM.smul := by rw [hwk]
    _ = (assoc_s ≫ₛ actWhisker_s) ≫ₛ (onProd_π ≫ₛ aM.smul) := cassoc _ _ _
    _ = (assoc_s ≫ₛ actWhisker_s) ≫ₛ (smul_s ≫ₛ π_s) := by rw [smul_s_fst]
    _ = ((assoc_s ≫ₛ actWhisker_s) ≫ₛ smul_s) ≫ₛ π_s := (cassoc _ _ _).symm

theorem twoFiberProductSlice_mul_smul_snd_aux
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    (((Base.assoc ≫ₛ Base.actWhisker) ≫ₛ Base.actionMaps.smul) ≫ₛ
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q) =
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G))
        (TwoFiberProductSliceCurve (M := M) p_strict q).toBase) ≫ₛ
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  change ((assoc_s ≫ₛ actWhisker_s) ≫ₛ smul_s) ≫ₛ ρ_s = trip₂ ≫ₛ ρ_s
  calc ((assoc_s ≫ₛ actWhisker_s) ≫ₛ smul_s) ≫ₛ ρ_s
      = (assoc_s ≫ₛ actWhisker_s) ≫ₛ (smul_s ≫ₛ ρ_s) := cassoc _ _ _
    _ = (assoc_s ≫ₛ actWhisker_s) ≫ₛ (pr_s ≫ₛ ρ_s) := by rw [smul_s_snd]
    _ = ((assoc_s ≫ₛ actWhisker_s) ≫ₛ pr_s) ≫ₛ ρ_s := (cassoc _ _ _).symm
    _ = (assoc_s ≫ₛ (actWhisker_s ≫ₛ pr_s)) ≫ₛ ρ_s := by
          rw [cassoc assoc_s actWhisker_s pr_s]
    _ = (assoc_s ≫ₛ (nested₂_s ≫ₛ smul_s)) ≫ₛ ρ_s := by rw [wsnd]
    _ = ((assoc_s ≫ₛ nested₂_s) ≫ₛ smul_s) ≫ₛ ρ_s :=
          congrArg (fun m => m ≫ₛ ρ_s) (cassoc assoc_s nested₂_s smul_s).symm
    _ = (drop_s ≫ₛ smul_s) ≫ₛ ρ_s := by rw [asnd]
    _ = drop_s ≫ₛ (smul_s ≫ₛ ρ_s) := cassoc _ _ _
    _ = drop_s ≫ₛ (pr_s ≫ₛ ρ_s) := by rw [smul_s_snd]
    _ = (drop_s ≫ₛ pr_s) ≫ₛ ρ_s := (cassoc _ _ _).symm
    _ = trip₂ ≫ₛ ρ_s := by rw [dsnd]

theorem twoFiberProductSlice_mul_smul_snd
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    ((Base.mulWhisker ≫ₛ Base.actionMaps.smul) ≫ₛ
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q) =
      (((Base.assoc ≫ₛ Base.actWhisker) ≫ₛ Base.actionMaps.smul) ≫ₛ
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q) := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  change (mulWhisker_s ≫ₛ smul_s) ≫ₛ ρ_s =
    ((assoc_s ≫ₛ actWhisker_s) ≫ₛ smul_s) ≫ₛ ρ_s
  have hRhs := twoFiberProductSlice_mul_smul_snd_aux (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  calc (mulWhisker_s ≫ₛ smul_s) ≫ₛ ρ_s
      = mulWhisker_s ≫ₛ (smul_s ≫ₛ ρ_s) := cassoc _ _ _
    _ = mulWhisker_s ≫ₛ (pr_s ≫ₛ ρ_s) := by rw [smul_s_snd]
    _ = (mulWhisker_s ≫ₛ pr_s) ≫ₛ ρ_s := (cassoc _ _ _).symm
    _ = trip₂ ≫ₛ ρ_s := by rw [msnd]
    _ = ((assoc_s ≫ₛ actWhisker_s) ≫ₛ smul_s) ≫ₛ ρ_s := hRhs.symm

theorem twoFiberProductSlice_mul_smul_iso
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (k : ((HodgeAtoms.tripDom (G := G)
      (TwoFiberProductSliceCurve (M := M) p_strict q).toBase).toSchPseudofunctor).obj V) :
    HEq (((Base.mulWhisker ≫ₛ Base.actionMaps.smul).app V).toFunctor.obj k).iso.hom
      ((((Base.assoc ≫ₛ Base.actWhisker) ≫ₛ Base.actionMaps.smul).app V).toFunctor.obj k).iso.hom := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have hmk := twoFiberProductSlice_hmk (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  have hwk := twoFiberProductSlice_hwk (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  rcases k with ⟨kf, ks, ki⟩
  let w := (mulWhisker_s.app V).toFunctor.obj ⟨kf, ks, ki⟩
  let z := (assoc_s.app V).toFunctor.obj ⟨kf, ks, ki⟩
  let t := (actWhisker_s.app V).toFunctor.obj z
  let u := (drop_s.app V).toFunctor.obj ⟨kf, ks, ki⟩
  have iso_hom_eq : ∀ {x y : U_s.toSchPseudofunctor.obj V} (h : x = y),
      x.iso.hom = eqToHom (congrArg (fun z => (p_strict.app V).toFunctor.obj z.fst) h) ≫
        y.iso.hom ≫ eqToHom (congrArg (fun z => (q.app V).toFunctor.obj z.snd) h.symm) := by
    intro x y h
    cases h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hprw : (pr_s.app V).toFunctor.obj w = (trip₂.app V).toFunctor.obj ⟨kf, ks, ki⟩ :=
    Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) msnd) ⟨kf, ks, ki⟩
  have hpru : (pr_s.app V).toFunctor.obj u = (trip₂.app V).toFunctor.obj ⟨kf, ks, ki⟩ :=
    Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) dsnd) ⟨kf, ks, ki⟩
  have prwu : (pr_s.app V).toFunctor.obj w = (pr_s.app V).toFunctor.obj u :=
    hprw.trans hpru.symm
  have prut : (pr_s.app V).toFunctor.obj t = (smul_s.app V).toFunctor.obj u := by
    have h1 : (pr_s.app V).toFunctor.obj t =
        ((actWhisker_s ≫ₛ pr_s).app V).toFunctor.obj z := rfl
    rw [wsnd] at h1
    have h2 : ((nested₂_s ≫ₛ smul_s).app V).toFunctor.obj z =
        (smul_s.app V).toFunctor.obj ((nested₂_s.app V).toFunctor.obj z) := rfl
    rw [h2] at h1
    have h3 : (nested₂_s.app V).toFunctor.obj z =
        (drop_s.app V).toFunctor.obj ⟨kf, ks, ki⟩ :=
      Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) asnd) ⟨kf, ks, ki⟩
    rw [h3] at h1
    exact h1
  have hmkV := congrArg (fun t' => (t'.app V).toFunctor) hmk
  have hwkV := congrArg (fun t' => (t'.app V).toFunctor) hwk
  have hfst : ((smul_s.app V).toFunctor.obj w).fst =
      ((smul_s.app V).toFunctor.obj t).fst := by
    rw [smul_s_fst_coord V w, smul_s_fst_coord V t]
    have hw : (onProd_π.app V).toFunctor.obj w =
        (aM.mulWhisker.app V).toFunctor.obj
          ((k3.app V).toFunctor.obj ⟨kf, ks, ki⟩) :=
      Functor.congr_obj hmkV ⟨kf, ks, ki⟩
    have ht : (onProd_π.app V).toFunctor.obj t =
        (aM.actWhisker.app V).toFunctor.obj
          ((aM.assoc.app V).toFunctor.obj
            ((k3.app V).toFunctor.obj ⟨kf, ks, ki⟩)) :=
      Functor.congr_obj hwkV ⟨kf, ks, ki⟩
    rw [hw, ht]
    exact Functor.congr_obj (congrArg (fun t' => (t'.app V).toFunctor) aM.mul_smul)
      ((k3.app V).toFunctor.obj ⟨kf, ks, ki⟩)
  have hsnd : ((smul_s.app V).toFunctor.obj w).snd =
      ((smul_s.app V).toFunctor.obj t).snd := by
    calc ((smul_s.app V).toFunctor.obj w).snd
        = (w.snd).snd := Base.actionMaps.smul_snd_coord V w
      _ = ((pr_s.app V).toFunctor.obj w).snd := rfl
      _ = ((pr_s.app V).toFunctor.obj u).snd := congrArg (fun q => q.snd) prwu
      _ = (u.snd).snd := rfl
      _ = ((smul_s.app V).toFunctor.obj u).snd :=
          (Base.actionMaps.smul_snd_coord V u).symm
      _ = ((pr_s.app V).toFunctor.obj t).snd := congrArg (fun q => q.snd) prut.symm
      _ = (t.snd).snd := rfl
      _ = ((smul_s.app V).toFunctor.obj t).snd :=
          (Base.actionMaps.smul_snd_coord V t).symm
  have cast_cancel_three : ∀ {C : Type (u + 1)} [Category C]
      {A1 A2 A3 P Y1 Y2 Y3 Q : C}
      (h1 : A2 = A1) (h2 : Y1 = Y2)
      (h1w : A1 = P) (h1e : Y1 = Q)
      (h2s : A2 = A3) (h2e : Y2 = Y3)
      (h3s : A3 = P) (h3e : Y3 = Q)
      (n : P ⟶ Q) (m1 : A1 ⟶ Y1) (m2 : A2 ⟶ Y2) (m3 : A3 ⟶ Y3)
      (hm1 : m1 = (eqToHom h1w ≫ n) ≫ eqToHom h1e.symm)
      (hm2 : m2 = (eqToHom h2s ≫ m3) ≫ eqToHom h2e.symm)
      (hm3 : m3 = (eqToHom h3s ≫ n) ≫ eqToHom h3e.symm),
      eqToHom h1 ≫ m1 ≫ eqToHom h2 = m2 := by
    intro C _ A1 A2 A3 P Y1 Y2 Y3 Q h1 h2 h1w h1e h2s h2e h3s h3e n m1 m2 m3 hm1 hm2 hm3
    cases h1
    cases h2
    cases h1w
    cases h2s
    cases h3s
    cases h1e
    cases h2e
    cases h3e
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm1 hm2 hm3 ⊢
    rw [hm1, hm2, hm3]
  let hw := Exists.choose (Base.actionMaps.smul_iso V w)
  let ew := congrArg (fun c => (q.app V).toFunctor.obj c) (Base.actionMaps.smul_snd_coord V w)
  let hp := congrArg (fun z => (p_strict.app V).toFunctor.obj z.fst) prwu
  let hq := congrArg (fun z => (q.app V).toFunctor.obj z.snd) prwu.symm
  have nw_eq : ((pr_s.app V).toFunctor.obj w).iso.hom =
      eqToHom hp ≫ ((pr_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hq :=
    iso_hom_eq prwu
  have hmw' : ((smul_s.app V).toFunctor.obj w).iso.hom =
      (eqToHom (hw.trans hp) ≫ ((pr_s.app V).toFunctor.obj u).iso.hom) ≫
        eqToHom (ew.trans hq.symm).symm := by
    calc ((smul_s.app V).toFunctor.obj w).iso.hom
        = (eqToHom hw ≫ ((pr_s.app V).toFunctor.obj w).iso.hom) ≫ eqToHom ew.symm :=
          smul_s_iso_eq V w
      _ = (eqToHom hw ≫ (eqToHom hp ≫ ((pr_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hq)) ≫
          eqToHom ew.symm := by rw [nw_eq]
      _ = ((eqToHom hw ≫ eqToHom hp) ≫ ((pr_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hq) ≫
          eqToHom ew.symm := by simp only [Category.assoc]
      _ = (eqToHom (hw.trans hp) ≫ ((pr_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hq) ≫
          eqToHom ew.symm := by rw [eqToHom_trans]
      _ = (eqToHom (hw.trans hp) ≫ ((pr_s.app V).toFunctor.obj u).iso.hom) ≫
          (eqToHom hq ≫ eqToHom ew.symm) := by simp only [Category.assoc]
      _ = (eqToHom (hw.trans hp) ≫ ((pr_s.app V).toFunctor.obj u).iso.hom) ≫
          eqToHom (hq.trans ew.symm) := by rw [eqToHom_trans]
      _ = (eqToHom (hw.trans hp) ≫ ((pr_s.app V).toFunctor.obj u).iso.hom) ≫
          eqToHom (ew.trans hq.symm).symm := by
            rw [show hq.trans ew.symm = (ew.trans hq.symm).symm from proof_irrel _ _]
  let ht := Exists.choose (Base.actionMaps.smul_iso V t)
  let et := congrArg (fun c => (q.app V).toFunctor.obj c) (Base.actionMaps.smul_snd_coord V t)
  let hpt := congrArg (fun z => (p_strict.app V).toFunctor.obj z.fst) prut
  let hqt := congrArg (fun z => (q.app V).toFunctor.obj z.snd) prut.symm
  have nt_eq : ((pr_s.app V).toFunctor.obj t).iso.hom =
      eqToHom hpt ≫ ((smul_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hqt :=
    iso_hom_eq prut
  have hmt' : ((smul_s.app V).toFunctor.obj t).iso.hom =
      (eqToHom (ht.trans hpt) ≫ ((smul_s.app V).toFunctor.obj u).iso.hom) ≫
        eqToHom (et.trans hqt.symm).symm := by
    calc ((smul_s.app V).toFunctor.obj t).iso.hom
        = (eqToHom ht ≫ ((pr_s.app V).toFunctor.obj t).iso.hom) ≫ eqToHom et.symm :=
          smul_s_iso_eq V t
      _ = (eqToHom ht ≫ (eqToHom hpt ≫ ((smul_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hqt)) ≫
          eqToHom et.symm := by rw [nt_eq]
      _ = ((eqToHom ht ≫ eqToHom hpt) ≫ ((smul_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hqt) ≫
          eqToHom et.symm := by simp only [Category.assoc]
      _ = (eqToHom (ht.trans hpt) ≫ ((smul_s.app V).toFunctor.obj u).iso.hom ≫ eqToHom hqt) ≫
          eqToHom et.symm := by rw [eqToHom_trans]
      _ = (eqToHom (ht.trans hpt) ≫ ((smul_s.app V).toFunctor.obj u).iso.hom) ≫
          (eqToHom hqt ≫ eqToHom et.symm) := by simp only [Category.assoc]
      _ = (eqToHom (ht.trans hpt) ≫ ((smul_s.app V).toFunctor.obj u).iso.hom) ≫
          eqToHom (hqt.trans et.symm) := by rw [eqToHom_trans]
      _ = (eqToHom (ht.trans hpt) ≫ ((smul_s.app V).toFunctor.obj u).iso.hom) ≫
          eqToHom (et.trans hqt.symm).symm := by
            rw [show hqt.trans et.symm = (et.trans hqt.symm).symm from proof_irrel _ _]
  let hu := Exists.choose (Base.actionMaps.smul_iso V u)
  let eu := congrArg (fun c => (q.app V).toFunctor.obj c) (Base.actionMaps.smul_snd_coord V u)
  have hmu' : ((smul_s.app V).toFunctor.obj u).iso.hom =
      (eqToHom hu ≫ ((pr_s.app V).toFunctor.obj u).iso.hom) ≫ eqToHom eu.symm :=
    smul_s_iso_eq V u
  have h1 := congrArg (fun x => (p_strict.app V).toFunctor.obj x) hfst.symm
  have h2 := congrArg (fun x => (q.app V).toFunctor.obj x) hsnd
  have hm : eqToHom h1 ≫ ((smul_s.app V).toFunctor.obj w).iso.hom ≫ eqToHom h2 =
      ((smul_s.app V).toFunctor.obj t).iso.hom :=
    cast_cancel_three (C := (B.toSchPseudofunctor.obj V).α) h1 h2 (hw.trans hp) (ew.trans hq.symm)
      (ht.trans hpt) (et.trans hqt.symm) hu eu
      ((pr_s.app V).toFunctor.obj u).iso.hom
      ((smul_s.app V).toFunctor.obj w).iso.hom
      ((smul_s.app V).toFunctor.obj t).iso.hom
      ((smul_s.app V).toFunctor.obj u).iso.hom
      hmw' hmt' hmu'
  exact twoFiberProduct_heq_of_eqToHom_comp h1 h2 hm


theorem twoFiberProductSlice_mul_smul
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (Base : TwoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM) :
    Base.mulWhisker ≫ₛ Base.actionMaps.smul =
      (Base.assoc ≫ₛ Base.actWhisker) ≫ₛ Base.actionMaps.smul := by
  classical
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
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  apply twoFiberProduct_hom_ext
  · exact twoFiberProductSlice_mul_smul_fst (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  · exact twoFiberProductSlice_mul_smul_snd (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  · intro V k
    exact twoFiberProductSlice_mul_smul_iso (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base V k

/-- Build the action data on the strict 2-fibre product `twoFibreProductStack p_strict q`. -/
noncomputable def twoFiberProductSliceActionPackage
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) :
    TwoFiberProductSliceActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM hp_inv := by
  classical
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
  let Base := twoFiberProductSliceBaseData (S := S) (G := G) (M := M) (B := B) (C := C)
    p_strict q aM hp_inv
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Base.actionMaps.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Base.actionMaps.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Base.actionMaps.onProduct_snd
  let smul_s : StackInGroupoids.Hom prod_s.X U_s := Base.actionMaps.smul
  have smul_s_fst : smul_s ≫ₛ π_s = onProd_π ≫ₛ aM.smul := Base.actionMaps.smul_fst
  have smul_s_snd : smul_s ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := Base.actionMaps.smul_snd
  have hsmulOver : smul_s ≫ₛ curve_s.toBase = prod_s.toBase := Base.actionMaps.smul_over
  have smul_s_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((onProd_π.app V).toFunctor.obj z) :=
    Base.actionMaps.smul_fst_coord
  have smul_s_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).snd = (z.snd).snd :=
    Base.actionMaps.smul_snd_coord
  have smul_s_iso_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : prod_s.X.toSchPseudofunctor.obj V),
      ((smul_s.app V).toFunctor.obj z).iso.hom =
        (eqToHom (Exists.choose (Base.actionMaps.smul_iso V z)) ≫
          ((pr_s.app V).toFunctor.obj z).iso.hom) ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
          (Base.actionMaps.smul_snd_coord V z)).symm :=
    fun V z => twoFiberProduct_eqToHom_comp_cancel
      (Exists.choose_spec (Base.actionMaps.smul_iso V z))
  let unitMap_s : StackInGroupoids.Hom U_s prod_s.X := Base.actionMaps.unitMap
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
  have ufst : unitMap_s ≫ₛ actFst (G := G) curve_s.toBase = unit₁ := Base.actionMaps.unitMap_fst
  have usnd : unitMap_s ≫ₛ pr_s =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := Base.actionMaps.unitMap_snd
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
  let drop_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.drop
  have dfst : drop_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ sq₂ := Base.drop_fst
  have dsnd : drop_s ≫ₛ pr_s = trip₂ := Base.drop_snd
  let mulWhisker_s : StackInGroupoids.Hom tripDom_s prod_s.X := Base.mulWhisker
  have mfst : mulWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = trip₁ ≫ₛ aM.mulStack :=
    Base.mulWhisker_fst
  have msnd : mulWhisker_s ≫ₛ pr_s = trip₂ := Base.mulWhisker_snd
  let actWhisker_s : StackInGroupoids.Hom nested_s prod_s.X := Base.actWhisker
  have wfst : actWhisker_s ≫ₛ actFst (G := G) curve_s.toBase = nested₁_s := Base.actWhisker_fst
  have wsnd : actWhisker_s ≫ₛ pr_s = nested₂_s ≫ₛ smul_s := Base.actWhisker_snd
  let assoc_s : StackInGroupoids.Hom tripDom_s nested_s := Base.assoc
  have afst : assoc_s ≫ₛ nested₁_s = trip₁ ≫ₛ sq₁ := Base.assoc_fst
  have asnd : assoc_s ≫ₛ nested₂_s = drop_s := Base.assoc_nested_snd
  have assfst : (assoc_s ≫ₛ nested₂_s) ≫ₛ actFst (G := G) curve_s.toBase =
      trip₁ ≫ₛ sq₂ := Base.assoc_nested_fst
  have asssnd : (assoc_s ≫ₛ nested₂_s) ≫ₛ pr_s = trip₂ := Base.assoc_nested_snd_proj
  let tripDom_M := tripDom (G := G) M.toBase
  let k3 : StackInGroupoids.Hom tripDom_s tripDom_M := Base.k3
  have k3fst : k3 ≫ₛ tripFst (G := G) M.toBase = trip₁ := Base.k3_fst
  have k3snd : k3 ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (gSqToS (G := G)) M.toBase = trip₂ ≫ₛ π_s := Base.k3_snd
  have h_one_smul := twoFiberProductSlice_one_smul (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  have h_mul_smul := twoFiberProductSlice_mul_smul (S := S) (G := G) (M := M) (B := B) (C := C) p_strict q aM Base
  -- Build the action on `U_s`.
  let aU_s : HodgeAtoms.DmStackGroupAction (G := G) U_s curve_s.toBase :=
    { smul := smul_s
      smul_over := hsmulOver
      unitMap := unitMap_s
      unitMap_fst := ufst
      unitMap_snd := usnd
      one_smul := h_one_smul
      schemeProdCompare := aM.schemeProdCompare
      schemeProdCompare_fst := aM.schemeProdCompare_fst
      schemeProdCompare_snd := aM.schemeProdCompare_snd
      mulStack := aM.mulStack
      mulStack_eq_monoidal := aM.mulStack_eq_monoidal
      mulStack_over := aM.mulStack_over
      mulWhisker := mulWhisker_s
      mulWhisker_fst := mfst
      mulWhisker_snd := msnd
      actWhisker := actWhisker_s
      actWhisker_fst := wfst
      actWhisker_snd := wsnd
      assoc := assoc_s
      assoc_fst := afst
      assoc_snd_fst := assfst
      assoc_snd_snd := asssnd
      mul_smul := h_mul_smul
      faceDrop := drop_s
      faceDrop_fst := dfst
      faceDrop_snd := dsnd }
  -- The equivariant projection on `U_s`.
  let m_s : HodgeAtoms.EquivariantDmStackMorphism U_s M.X curve_s.toBase M.toBase
      π_s aU_s aM :=
    { overBase := rfl
      onProduct := onProd_π
      onProduct_fst := onProd_π_fst
      onProduct_snd := onProd_π_snd
      smul_hom := by
        calc
          aU_s.smul ≫ₛ π_s = smul_s ≫ₛ π_s := rfl
          _ = onProd_π ≫ₛ aM.smul := smul_s_fst
          _ = (onProd_π ≫ₛ aM.smul) := rfl }
  have hsmul_fst_formula : (aU_s.smul ≫ₛ π_s) = onProd_π ≫ₛ aM.smul := smul_s_fst
  have hsmul_snd_formula : aU_s.smul ≫ₛ ρ_s = pr_s ≫ₛ ρ_s := smul_s_snd
  refine
    { action := aU_s
      projection := m_s
      smul_snd := Base.actionMaps.smul_snd
      smul_fst_coord := Base.actionMaps.smul_fst_coord
      smul_snd_coord := Base.actionMaps.smul_snd_coord
      smul_iso := Base.actionMaps.smul_iso
      assoc_snd := Base.assoc_nested_snd }

end HodgeAtoms
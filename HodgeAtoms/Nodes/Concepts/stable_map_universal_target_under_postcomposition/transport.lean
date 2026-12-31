module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.slice_maps
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.slice_laws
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

/-- The data produced for the 2-fibre-product action: the action, its projection to the
original stack, the strict action-on-the-second-projection equality, the coordinate
formulas for the action on objects, the structure-isomorphism formula, and the
equivariant section lift for any equivariant section of `q`. -/
structure TwoFiberProductActionPackage
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p_strict)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) where
  /-- The action on `twoFibreProductStack p q`. -/
  action : HodgeAtoms.DmStackGroupAction (G := G)
    (HodgeAtoms.Stack.twoFibreProductStack p q)
    (Pseudofunctor.StrongTrans.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase)
  /-- The equivariant projection from the 2-fibre product to `M`. -/
  projection : HodgeAtoms.EquivariantDmStackMorphism
    (HodgeAtoms.Stack.twoFibreProductStack p q) M.X
    (Pseudofunctor.StrongTrans.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase)
    M.toBase
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q)
    action aM
  /-- The action followed by the second projection is the projection to the curve then the
  second projection. -/
  smul_rho : Pseudofunctor.StrongTrans.vcomp action.smul
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q) =
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase⟩)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q)
  /-- The first coordinate of the action is the original action on the projected point. -/
  smul_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase⟩).X.toSchPseudofunctor.obj V),
      (((action.smul.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((projection.onProduct.app V).toFunctor.obj z))
  /-- The second coordinate of the action is the curve coordinate of the point. -/
  smul_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase⟩).X.toSchPseudofunctor.obj V),
      (((action.smul.app V).toFunctor.obj z).snd = (z.snd).snd)
  /-- The structure-isomorphism formula for the action on objects. -/
  smul_iso : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G
        ⟨HodgeAtoms.Stack.twoFibreProductStack p q,
          Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase⟩).X.toSchPseudofunctor.obj V),
      let u := z.snd
      let zM := (projection.onProduct.app V).toFunctor.obj z
      let yM := (aM.smul.app V).toFunctor.obj zM
      ∃ h_eq : (p_strict.app V).toFunctor.obj yM =
          (p_strict.app V).toFunctor.obj u.fst,
        eqToHom (congrArg (fun a => (p.app V).toFunctor.obj a)
            (smul_fst_coord V z).symm) ≫
          ((action.smul.app V).toFunctor.obj z).iso.hom ≫
          eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
            (smul_snd_coord V z)) =
        (ψ.hom.as.app V).toNatTrans.app yM ≫ eqToHom h_eq ≫
          (ψ.inv.as.app V).toNatTrans.app u.fst ≫ u.iso.hom
  /-- Equivariant sections lift along any equivariant section of `q`. -/
  sections : ∀ (s : StackInGroupoids.Hom B C)
      (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := B.toSchPseudofunctor) (G := B.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.vcomp s q)),
      ∃ (σ : StackInGroupoids.Hom M.X (HodgeAtoms.Stack.twoFibreProductStack p q))
        (_sec : HodgeAtoms.EquivariantDmStackMorphism M.X
          (HodgeAtoms.Stack.twoFibreProductStack p q)
          M.toBase
          (Pseudofunctor.StrongTrans.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase)
          σ aM action),
        Pseudofunctor.StrongTrans.vcomp σ
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) =
          Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ∧
        Pseudofunctor.StrongTrans.vcomp σ
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q) =
          Pseudofunctor.StrongTrans.vcomp p_strict s ∧
        ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : M.X.toSchPseudofunctor.obj V),
          ∃ (_hfst : ((σ.app V).toFunctor.obj x).fst = x)
            (_hsnd : ((σ.app V).toFunctor.obj x).snd =
              ((s.app V).toFunctor.obj ((p_strict.app V).toFunctor.obj x))),
            HEq ((σ.app V).toFunctor.obj x).iso.hom
              ((ψ.hom.as.app V).toNatTrans.app x ≫
                (γ.hom.as.app V).toNatTrans.app
                  ((p_strict.app V).toFunctor.obj x))

theorem twoFiberProductSlice_section
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict)
    (s : StackInGroupoids.Hom B C)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := B.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) (s ≫ₛ q)) :
    let U_s := HodgeAtoms.Stack.twoFibreProductStack p_strict q
    let curve_s : StackOver S :=
      ⟨U_s, TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q ≫ₛ M.toBase⟩
    let Slice := twoFiberProductSliceActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
      p_strict q aM hp_inv
    ∃ (σ : StackInGroupoids.Hom M.X U_s)
      (_sec : HodgeAtoms.EquivariantDmStackMorphism M.X U_s M.toBase curve_s.toBase σ aM Slice.action),
      σ ≫ₛ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p_strict q =
          Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ∧
      σ ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p_strict q = p_strict ≫ₛ s ∧
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : M.X.toSchPseudofunctor.obj V),
        ∃ (_hfst : ((σ.app V).toFunctor.obj x).fst = x)
          (_hsnd : ((σ.app V).toFunctor.obj x).snd =
            ((s.app V).toFunctor.obj ((p_strict.app V).toFunctor.obj x))),
          HEq ((σ.app V).toFunctor.obj x).iso.hom
            ((γ.hom.as.app V).toNatTrans.app ((p_strict.app V).toFunctor.obj x)) := by
  classical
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
  let Slice := twoFiberProductSliceActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
    p_strict q aM hp_inv
  have cassoc : ∀ {A B D E : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
      (c : StackInGroupoids.Hom D E),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{u}) a b c
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let hF := Pseudofunctor.StrongTrans.homCategory
    (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)
  let eh1 : @Iso _ hF
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ≫ₛ p_strict) p_strict :=
    eqToIso (id_comp_s p_strict)
  let eh2 : @Iso _ hF p_strict
      (p_strict ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) :=
    eqToIso (comp_id_s p_strict).symm
  let eh3 : @Iso _ hF
      (p_strict ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor)
      (p_strict ≫ₛ (s ≫ₛ q)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (a := M.X.toSchPseudofunctor) (b := B.toSchPseudofunctor)
      (c := B.toSchPseudofunctor) p_strict γ
  let eh4 : @Iso _ hF (p_strict ≫ₛ (s ≫ₛ q)) ((p_strict ≫ₛ s) ≫ₛ q) :=
    eqToIso (cassoc p_strict s q).symm
  let e_s : @Iso _ hF
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ≫ₛ p_strict)
      ((p_strict ≫ₛ s) ≫ₛ q) :=
    @Iso.trans _ hF _ _ _ eh1 (@Iso.trans _ hF _ _ _ eh2 (@Iso.trans _ hF _ _ _ eh3 eh4))
  let σ_s : StackInGroupoids.Hom M.X U_s :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p_strict q
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) (p_strict ≫ₛ s) e_s
  have hσfst : σ_s ≫ₛ π_s = Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor :=
    twoFiberProduct_lift_comp_fst_eq
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) (p_strict ≫ₛ s) e_s
  have hσsnd : σ_s ≫ₛ ρ_s = p_strict ≫ₛ s :=
    twoFiberProduct_lift_comp_snd_eq
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) (p_strict ≫ₛ s) e_s
  have hσover : σ_s ≫ₛ curve_s.toBase = M.toBase := by
    calc σ_s ≫ₛ curve_s.toBase = σ_s ≫ₛ (π_s ≫ₛ M.toBase) := rfl
      _ = (σ_s ≫ₛ π_s) ≫ₛ M.toBase := by simp only [cassoc]
      _ = Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ≫ₛ M.toBase := by rw [hσfst]
      _ = M.toBase := id_comp_s M.toBase
  have hσiso : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : M.X.toSchPseudofunctor.obj V),
      HEq ((σ_s.app V).toFunctor.obj x).iso.hom
        ((γ.hom.as.app V).toNatTrans.app ((p_strict.app V).toFunctor.obj x)) := by
    intro V x
    have hiso : ((σ_s.app V).toFunctor.obj x).iso =
        TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} p_strict q
          (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) (p_strict ≫ₛ s) e_s V x :=
      TauCeti.Stack.twoFiberProduct.liftApp_obj_iso p_strict q
        (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) (p_strict ≫ₛ s) e_s V x
    rw [hiso, TauCeti.Stack.twoFiberProduct.liftIso_hom]
    have hhom : (e_s.hom.as.app V).toNatTrans.app x =
        (γ.hom.as.app V).toNatTrans.app ((p_strict.app V).toFunctor.obj x) := by
      dsimp only [e_s, eh1, eh2, eh3, eh4]
      simp only [Iso.trans_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        CategoryTheory.eqToIso.hom,
        Pseudofunctor.StrongTrans.eqToHom_as_app,
        Bicategory.whiskerLeftIso_hom,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        CategoryTheory.Cat.whiskerLeft_app,
        CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]
    exact heq_of_eq hhom

  have hOnProdσBase : actFst (G := G) M.toBase ≫ₛ groupToBase (G := G) =
      (pr_M ≫ₛ σ_s) ≫ₛ curve_s.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let onProd_σ_s : StackInGroupoids.Hom prod_M.X prod_s.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := curve_s.toBase)
      (actFst (G := G) M.toBase) (pr_M ≫ₛ σ_s) hOnProdσBase
  have onProdσ_fst : onProd_σ_s ≫ₛ actFst (G := G) curve_s.toBase =
      actFst (G := G) M.toBase :=
    schemeStackPullbackPair_fst _ _ hOnProdσBase
  have onProdσ_snd : onProd_σ_s ≫ₛ pr_s = pr_M ≫ₛ σ_s :=
    schemeStackPullbackPair_snd _ _ hOnProdσBase
  have honProd_onProd : onProd_σ_s ≫ₛ Slice.projection.onProduct =
      Pseudofunctor.StrongTrans.id prod_M.X.toSchPseudofunctor := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := M.X) (toBase := M.toBase) (G := G)
    · calc (onProd_σ_s ≫ₛ Slice.projection.onProduct) ≫ₛ actFst (G := G) M.toBase
          = onProd_σ_s ≫ₛ (Slice.projection.onProduct ≫ₛ actFst (G := G) M.toBase) := by
            simp only [cassoc]
        _ = onProd_σ_s ≫ₛ actFst (G := G) curve_s.toBase := by
            rw [Slice.projection.onProduct_fst]
        _ = actFst (G := G) M.toBase := onProdσ_fst
        _ = Pseudofunctor.StrongTrans.id prod_M.X.toSchPseudofunctor ≫ₛ
              actFst (G := G) M.toBase := (id_comp_s (actFst (G := G) M.toBase)).symm
    · calc (onProd_σ_s ≫ₛ Slice.projection.onProduct) ≫ₛ pr_M
          = onProd_σ_s ≫ₛ (Slice.projection.onProduct ≫ₛ pr_M) := by simp only [cassoc]
        _ = onProd_σ_s ≫ₛ (pr_s ≫ₛ π_s) := by rw [Slice.projection.onProduct_snd]
        _ = (onProd_σ_s ≫ₛ pr_s) ≫ₛ π_s := by simp only [cassoc]
        _ = (pr_M ≫ₛ σ_s) ≫ₛ π_s := by rw [onProdσ_snd]
        _ = pr_M ≫ₛ (σ_s ≫ₛ π_s) := by simp only [cassoc]
        _ = pr_M ≫ₛ Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor := by rw [hσfst]
        _ = pr_M := comp_id_s pr_M
        _ = Pseudofunctor.StrongTrans.id prod_M.X.toSchPseudofunctor ≫ₛ pr_M :=
            (id_comp_s pr_M).symm
  have hmul : aM.smul ≫ₛ σ_s = onProd_σ_s ≫ₛ Slice.action.smul := by
    apply twoFiberProduct_hom_ext
    · calc (aM.smul ≫ₛ σ_s) ≫ₛ π_s
          = aM.smul ≫ₛ (σ_s ≫ₛ π_s) := by simp only [cassoc]
        _ = aM.smul ≫ₛ Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor := by rw [hσfst]
        _ = aM.smul := comp_id_s aM.smul
        _ = Pseudofunctor.StrongTrans.id prod_M.X.toSchPseudofunctor ≫ₛ aM.smul :=
            (id_comp_s aM.smul).symm
        _ = (onProd_σ_s ≫ₛ Slice.projection.onProduct) ≫ₛ aM.smul := by rw [honProd_onProd]
        _ = onProd_σ_s ≫ₛ (Slice.projection.onProduct ≫ₛ aM.smul) := by simp only [cassoc]
        _ = onProd_σ_s ≫ₛ (Slice.action.smul ≫ₛ π_s) := by
            rw [Slice.projection.smul_hom]
        _ = (onProd_σ_s ≫ₛ Slice.action.smul) ≫ₛ π_s := by simp only [cassoc]
    · calc (aM.smul ≫ₛ σ_s) ≫ₛ ρ_s
          = aM.smul ≫ₛ (σ_s ≫ₛ ρ_s) := by simp only [cassoc]
        _ = aM.smul ≫ₛ (p_strict ≫ₛ s) := by rw [hσsnd]
        _ = (aM.smul ≫ₛ p_strict) ≫ₛ s := by simp only [cassoc]
        _ = (pr_M ≫ₛ p_strict) ≫ₛ s := by rw [hp_inv]
        _ = pr_M ≫ₛ (p_strict ≫ₛ s) := by simp only [cassoc]
        _ = (pr_M ≫ₛ σ_s) ≫ₛ ρ_s := by
            rw [cassoc pr_M σ_s ρ_s, hσsnd]
        _ = (onProd_σ_s ≫ₛ pr_s) ≫ₛ ρ_s := by rw [onProdσ_snd]
        _ = onProd_σ_s ≫ₛ (pr_s ≫ₛ ρ_s) := by simp only [cassoc]
        _ = onProd_σ_s ≫ₛ (Slice.action.smul ≫ₛ ρ_s) := by rw [Slice.smul_snd]
        _ = (onProd_σ_s ≫ₛ Slice.action.smul) ≫ₛ ρ_s := by simp only [cassoc]
    · intro V z
      let x := (aM.smul.app V).toFunctor.obj z
      let y := (pr_M.app V).toFunctor.obj z
      let w := (onProd_σ_s.app V).toFunctor.obj z
      have hxy : (p_strict.app V).toFunctor.obj x =
          (p_strict.app V).toFunctor.obj y :=
        Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) hp_inv) z
      have hprw : (pr_s.app V).toFunctor.obj w = (σ_s.app V).toFunctor.obj y :=
        Functor.congr_obj
          (congrArg (fun t => (t.app V).toFunctor) onProdσ_snd) z
      have iso_hom_heq : ∀ {a b : U_s.toSchPseudofunctor.obj V} (h : a = b),
          HEq a.iso.hom b.iso.hom := by
        intro a b h
        cases h
        exact HEq.refl _
      have hPr : HEq ((pr_s.app V).toFunctor.obj w).iso.hom
          ((σ_s.app V).toFunctor.obj y).iso.hom := iso_hom_heq hprw
      have hBspec := Exists.choose_spec (Slice.smul_iso V w)
      let hB := Exists.choose (Slice.smul_iso V w)
      let eB := congrArg (fun c => (q.app V).toFunctor.obj c)
        (Slice.smul_snd_coord V w)
      have hBm : eqToHom hB.symm ≫
            ((Slice.action.smul.app V).toFunctor.obj w).iso.hom ≫ eqToHom eB =
          ((pr_s.app V).toFunctor.obj w).iso.hom := by
        rw [hBspec, ← Category.assoc, eqToHom_trans,
          show hB.symm.trans hB = rfl from proof_irrel _ _, eqToHom_refl,
          Category.id_comp]
      have hB : HEq ((Slice.action.smul.app V).toFunctor.obj w).iso.hom
          ((pr_s.app V).toFunctor.obj w).iso.hom :=
        twoFiberProduct_heq_of_eqToHom_comp hB.symm eB hBm
      have hγγ : HEq ((γ.hom.as.app V).toNatTrans.app ((p_strict.app V).toFunctor.obj x))
          ((γ.hom.as.app V).toNatTrans.app ((p_strict.app V).toFunctor.obj y)) := by
        have nat_heq : ∀ {a b : ↑(B.toSchPseudofunctor.obj V)} (h : a = b),
            HEq ((γ.hom.as.app V).toNatTrans.app a)
              ((γ.hom.as.app V).toNatTrans.app b) := by
          intro a b h
          cases h
          exact HEq.refl _
        exact nat_heq hxy
      change HEq ((σ_s.app V).toFunctor.obj x).iso.hom
        ((Slice.action.smul.app V).toFunctor.obj w).iso.hom
      exact (hσiso V x).trans (hγγ.trans ((hσiso V y).symm.trans
        (hPr.symm.trans hB.symm)))
  let sec_s : HodgeAtoms.EquivariantDmStackMorphism M.X U_s M.toBase curve_s.toBase σ_s aM Slice.action :=
    { overBase := hσover
      onProduct := onProd_σ_s
      onProduct_fst := onProdσ_fst
      onProduct_snd := onProdσ_snd
      smul_hom := hmul }
  refine ⟨σ_s, sec_s, hσfst, hσsnd, ?_⟩
  intro V x
  have hfst : ((σ_s.app V).toFunctor.obj x).fst = x :=
    Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) hσfst) x
  have hsnd : ((σ_s.app V).toFunctor.obj x).snd =
      (s.app V).toFunctor.obj ((p_strict.app V).toFunctor.obj x) :=
    Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) hσsnd) x
  exact ⟨hfst, hsnd, hσiso V x⟩

noncomputable def twoFiberProductActionPackage
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p_strict)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) :
    TwoFiberProductActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
      p p_strict q ψ aM hp_inv := by
  classical
  let Slice := twoFiberProductSliceActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
    p_strict q aM hp_inv
  have cassoc : ∀ {A B D E : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
      (c : StackInGroupoids.Hom D E),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{u}) a b c
  let U := HodgeAtoms.Stack.twoFibreProductStack p q
  let π : StackInGroupoids.Hom U M.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
  let curve : StackOver S := ⟨U, π ≫ₛ M.toBase⟩
  let prod := HodgeAtoms.Stack.groupSchemeActionProduct G curve
  let pr : StackInGroupoids.Hom prod.X U :=
    HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G curve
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
  let onProd_π : StackInGroupoids.Hom prod_s.X prod_M.X := Slice.projection.onProduct
  have onProd_π_fst : onProd_π ≫ₛ actFst (G := G) M.toBase =
      actFst (G := G) curve_s.toBase := Slice.projection.onProduct_fst
  have onProd_π_snd : onProd_π ≫ₛ pr_M = pr_s ≫ₛ π_s := Slice.projection.onProduct_snd
  let unit₁ : StackInGroupoids.Hom U_s (schemeStack G.left) :=
    curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))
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
  have asnd : Slice.action.assoc ≫ₛ nested₂_s = Slice.action.faceDrop := Slice.assoc_snd
  let tripDom_M := tripDom (G := G) M.toBase
  -- Transport along `Φ : U_s ⟶ U`.
  have id_comp_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ f = f :=
    fun f => Category.id_comp (obj := StackInGroupoids.{u}) f
  have comp_id_s : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  let Φ : StackInGroupoids.Hom U_s U := twoFiberProductChangeLeft q ψ
  let Φinv : StackInGroupoids.Hom U U_s := twoFiberProductChangeLeft q ψ.symm
  have hΦπ : Φ ≫ₛ π = π_s := twoFiberProductChangeLeft_comp_fst q ψ
  have hΦρ : Φ ≫ₛ ρ = ρ_s := twoFiberProductChangeLeft_comp_snd q ψ
  have hΦbase : Φ ≫ₛ curve.toBase = curve_s.toBase := by
    calc
      Φ ≫ₛ curve.toBase = Φ ≫ₛ (π ≫ₛ M.toBase) := rfl
      _ = (Φ ≫ₛ π) ≫ₛ M.toBase := by simp only [cassoc]
      _ = π_s ≫ₛ M.toBase := by rw [hΦπ]
      _ = curve_s.toBase := rfl
  have hΦinvπ : Φinv ≫ₛ π_s = π := twoFiberProductChangeLeft_comp_fst q ψ.symm
  have hΦinvρ : Φinv ≫ₛ ρ_s = ρ := twoFiberProductChangeLeft_comp_snd q ψ.symm
  have hΦinvbase : Φinv ≫ₛ curve_s.toBase = curve.toBase := by
    calc
      Φinv ≫ₛ curve_s.toBase = Φinv ≫ₛ (π_s ≫ₛ M.toBase) := rfl
      _ = (Φinv ≫ₛ π_s) ≫ₛ M.toBase := by simp only [cassoc]
      _ = π ≫ₛ M.toBase := by rw [hΦinvπ]
      _ = curve.toBase := rfl
  have hΦcomp : Φ ≫ₛ Φinv =
      Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor :=
    twoFiberProductChangeLeft_comp_inv q ψ
  have hΦinvcomp : Φinv ≫ₛ Φ =
      Pseudofunctor.StrongTrans.id U.toSchPseudofunctor :=
    twoFiberProductChangeLeft_inv_comp q ψ
  -- The structure isomorphism of an object transported along `Φ`.
  have hPhiHom :
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (u' : U_s.toSchPseudofunctor.obj V),
      ((Φ.app V).toFunctor.obj u').iso.hom =
        (ψ.hom.as.app V).toNatTrans.app u'.fst ≫ u'.iso.hom := by
    intro V u'
    have h := twoFiberProductChangeLeft_app_obj_iso q ψ V u'
    have h2 : ((Φ.app V).toFunctor.obj u').iso =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).app u'.fst ≪≫ u'.iso :=
      eq_of_heq h
    rw [h2, Iso.trans_hom, CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom]
    simp only [Pseudofunctor.StrongTrans.isoApp_hom]
  -- The structure isomorphism of an object transported along `Φinv`.
  have hPhiInvIso :
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (u' : U.toSchPseudofunctor.obj V),
      ((Φinv.app V).toFunctor.obj u').iso.hom =
        (ψ.inv.as.app V).toNatTrans.app u'.fst ≫ u'.iso.hom := by
    intro V u'
    have h := twoFiberProductChangeLeft_app_obj_iso q ψ.symm V u'
    have h2 : ((Φinv.app V).toFunctor.obj u').iso =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ.symm V)).app u'.fst ≪≫ u'.iso :=
      eq_of_heq h
    rw [h2, Iso.trans_hom, CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom]
    simp only [Pseudofunctor.StrongTrans.isoApp_hom, CategoryTheory.Iso.symm_hom]
  -- `id_G × Φ` and `id_G × Φinv` on action products.
  have hActBase_s : actFst (G := G) curve_s.toBase ≫ₛ groupToBase (G := G) = prod_s.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hActBase : actFst (G := G) curve.toBase ≫ₛ groupToBase (G := G) = prod.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hOnProdΦBase : actFst (G := G) curve_s.toBase ≫ₛ groupToBase (G := G) =
      (pr_s ≫ₛ Φ) ≫ₛ curve.toBase := by
    calc
      actFst (G := G) curve_s.toBase ≫ₛ groupToBase (G := G) = prod_s.toBase := hActBase_s
      _ = pr_s ≫ₛ curve_s.toBase := rfl
      _ = (pr_s ≫ₛ Φ) ≫ₛ curve.toBase := by
        simp only [cassoc]
        rw [hΦbase]
  let onProd_Φ : StackInGroupoids.Hom prod_s.X prod.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := curve.toBase)
      (actFst (G := G) curve_s.toBase) (pr_s ≫ₛ Φ) hOnProdΦBase
  have onProd_Φ_fst : onProd_Φ ≫ₛ actFst (G := G) curve.toBase =
      actFst (G := G) curve_s.toBase :=
    schemeStackPullbackPair_fst _ _ hOnProdΦBase
  have onProd_Φ_snd : onProd_Φ ≫ₛ pr = pr_s ≫ₛ Φ :=
    schemeStackPullbackPair_snd _ _ hOnProdΦBase
  have hOnProdΦinvBase : actFst (G := G) curve.toBase ≫ₛ groupToBase (G := G) =
      (pr ≫ₛ Φinv) ≫ₛ curve_s.toBase := by
    calc
      actFst (G := G) curve.toBase ≫ₛ groupToBase (G := G) = prod.toBase := hActBase
      _ = pr ≫ₛ curve.toBase := rfl
      _ = (pr ≫ₛ Φinv) ≫ₛ curve_s.toBase := by
        simp only [cassoc]
        rw [hΦinvbase]
  let onProd_Φ_inv : StackInGroupoids.Hom prod.X prod_s.X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := curve_s.toBase)
      (actFst (G := G) curve.toBase) (pr ≫ₛ Φinv) hOnProdΦinvBase
  have onProd_Φ_inv_fst : onProd_Φ_inv ≫ₛ actFst (G := G) curve_s.toBase =
      actFst (G := G) curve.toBase :=
    schemeStackPullbackPair_fst _ _ hOnProdΦinvBase
  have onProd_Φ_inv_snd : onProd_Φ_inv ≫ₛ pr_s = pr ≫ₛ Φinv :=
    schemeStackPullbackPair_snd _ _ hOnProdΦinvBase
  have onProd_Φ_comp_inv : onProd_Φ ≫ₛ onProd_Φ_inv =
      Pseudofunctor.StrongTrans.id prod_s.X.toSchPseudofunctor := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := U_s) (toBase := curve_s.toBase) (G := G)
    · calc
        (onProd_Φ ≫ₛ onProd_Φ_inv) ≫ₛ actFst (G := G) curve_s.toBase
          = onProd_Φ ≫ₛ (onProd_Φ_inv ≫ₛ actFst (G := G) curve_s.toBase) :=
            by simp only [cassoc]
        _ = onProd_Φ ≫ₛ actFst (G := G) curve.toBase := by rw [onProd_Φ_inv_fst]
        _ = actFst (G := G) curve_s.toBase := onProd_Φ_fst
        _ = Pseudofunctor.StrongTrans.id prod_s.X.toSchPseudofunctor ≫ₛ
              actFst (G := G) curve_s.toBase := (id_comp_s _).symm
    · calc
        (onProd_Φ ≫ₛ onProd_Φ_inv) ≫ₛ pr_s
          = onProd_Φ ≫ₛ (onProd_Φ_inv ≫ₛ pr_s) := by simp only [cassoc]
        _ = onProd_Φ ≫ₛ (pr ≫ₛ Φinv) := by rw [onProd_Φ_inv_snd]
        _ = (onProd_Φ ≫ₛ pr) ≫ₛ Φinv := (by simp only [cassoc])
        _ = (pr_s ≫ₛ Φ) ≫ₛ Φinv := by rw [onProd_Φ_snd]
        _ = pr_s ≫ₛ (Φ ≫ₛ Φinv) := by simp only [cassoc]
        _ = pr_s ≫ₛ Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor := by rw [hΦcomp]
        _ = pr_s := comp_id_s _
        _ = Pseudofunctor.StrongTrans.id prod_s.X.toSchPseudofunctor ≫ₛ pr_s :=
            (id_comp_s _).symm
  have onProd_Φ_inv_comp : onProd_Φ_inv ≫ₛ onProd_Φ =
      Pseudofunctor.StrongTrans.id prod.X.toSchPseudofunctor := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := U) (toBase := curve.toBase) (G := G)
    · calc
        (onProd_Φ_inv ≫ₛ onProd_Φ) ≫ₛ actFst (G := G) curve.toBase
          = onProd_Φ_inv ≫ₛ (onProd_Φ ≫ₛ actFst (G := G) curve.toBase) :=
            by simp only [cassoc]
        _ = onProd_Φ_inv ≫ₛ actFst (G := G) curve_s.toBase := by rw [onProd_Φ_fst]
        _ = actFst (G := G) curve.toBase := onProd_Φ_inv_fst
        _ = Pseudofunctor.StrongTrans.id prod.X.toSchPseudofunctor ≫ₛ
              actFst (G := G) curve.toBase := (id_comp_s _).symm
    · calc
        (onProd_Φ_inv ≫ₛ onProd_Φ) ≫ₛ pr
          = onProd_Φ_inv ≫ₛ (onProd_Φ ≫ₛ pr) := by simp only [cassoc]
        _ = onProd_Φ_inv ≫ₛ (pr_s ≫ₛ Φ) := by rw [onProd_Φ_snd]
        _ = (onProd_Φ_inv ≫ₛ pr_s) ≫ₛ Φ := (by simp only [cassoc])
        _ = (pr ≫ₛ Φinv) ≫ₛ Φ := by rw [onProd_Φ_inv_snd]
        _ = pr ≫ₛ (Φinv ≫ₛ Φ) := by simp only [cassoc]
        _ = pr ≫ₛ Pseudofunctor.StrongTrans.id U.toSchPseudofunctor := by rw [hΦinvcomp]
        _ = pr := comp_id_s _
        _ = Pseudofunctor.StrongTrans.id prod.X.toSchPseudofunctor ≫ₛ pr :=
            (id_comp_s _).symm
  -- Triple product maps along `Φ` and `Φinv`.
  let tripDom := tripDom (G := G) curve.toBase
  let trip₁_U : StackInGroupoids.Hom tripDom (gSq (G := G)) :=
    tripFst (G := G) curve.toBase
  let trip₂_U : StackInGroupoids.Hom tripDom U :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) curve.toBase
  have hTrip_s : trip₁ ≫ₛ gSqToS (G := G) = trip₂ ≫ₛ curve_s.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hk3_Φ_base : trip₁ ≫ₛ gSqToS (G := G) = (trip₂ ≫ₛ Φ) ≫ₛ curve.toBase := by
    calc
      trip₁ ≫ₛ gSqToS (G := G) = trip₂ ≫ₛ curve_s.toBase := hTrip_s
      _ = trip₂ ≫ₛ (Φ ≫ₛ curve.toBase) := by rw [hΦbase]
      _ = (trip₂ ≫ₛ Φ) ≫ₛ curve.toBase := (by simp only [cassoc])
  let k3_Φ : StackInGroupoids.Hom tripDom_s tripDom :=
    schemeStackPullbackPair (f := gSqToS (G := G)) (g := curve.toBase)
      trip₁ (trip₂ ≫ₛ Φ) hk3_Φ_base
  have k3_Φ_fst : k3_Φ ≫ₛ trip₁_U = trip₁ :=
    schemeStackPullbackPair_fst _ _ hk3_Φ_base
  have k3_Φ_snd : k3_Φ ≫ₛ trip₂_U = trip₂ ≫ₛ Φ :=
    schemeStackPullbackPair_snd _ _ hk3_Φ_base
  have hk3_Φinv_base : trip₁_U ≫ₛ gSqToS (G := G) = (trip₂_U ≫ₛ Φinv) ≫ₛ curve_s.toBase := by
    calc
      trip₁_U ≫ₛ gSqToS (G := G) = trip₂_U ≫ₛ curve.toBase := by
        apply strongTrans_eq_of_pt (P := yoneda.obj S)
        intro V x
        exact Discrete.eq_of_hom x.iso.hom
      _ = trip₂_U ≫ₛ (Φinv ≫ₛ curve_s.toBase) := by rw [hΦinvbase]
      _ = (trip₂_U ≫ₛ Φinv) ≫ₛ curve_s.toBase := (by simp only [cassoc])
  let k3_Φ_inv : StackInGroupoids.Hom tripDom tripDom_s :=
    schemeStackPullbackPair (f := gSqToS (G := G)) (g := curve_s.toBase)
      trip₁_U (trip₂_U ≫ₛ Φinv) hk3_Φinv_base
  have k3_Φ_inv_fst : k3_Φ_inv ≫ₛ trip₁ = trip₁_U :=
    schemeStackPullbackPair_fst _ _ hk3_Φinv_base
  have k3_Φ_inv_snd : k3_Φ_inv ≫ₛ trip₂ = trip₂_U ≫ₛ Φinv :=
    schemeStackPullbackPair_snd _ _ hk3_Φinv_base
  -- Nested action product maps along `Φ` and `Φinv`.
  let nested := twoFibreProductStack (groupToBase (G := G)) prod.toBase
  let nested₁_U : StackInGroupoids.Hom nested (schemeStack G.left) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (groupToBase (G := G)) prod.toBase
  let nested₂_U : StackInGroupoids.Hom nested prod.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G)) prod.toBase
  have hNested_s : nested₁_s ≫ₛ groupToBase (G := G) = nested₂_s ≫ₛ prod_s.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hNested_Φ_base : nested₁_s ≫ₛ groupToBase (G := G) =
      (nested₂_s ≫ₛ onProd_Φ) ≫ₛ prod.toBase := by
    have hOnProdBase : onProd_Φ ≫ₛ prod.toBase = prod_s.toBase := by
      calc
        onProd_Φ ≫ₛ prod.toBase = onProd_Φ ≫ₛ (pr ≫ₛ curve.toBase) := rfl
        _ = (onProd_Φ ≫ₛ pr) ≫ₛ curve.toBase := by simp only [cassoc]
        _ = (pr_s ≫ₛ Φ) ≫ₛ curve.toBase := by rw [onProd_Φ_snd]
        _ = pr_s ≫ₛ (Φ ≫ₛ curve.toBase) := (by simp only [cassoc])
        _ = pr_s ≫ₛ curve_s.toBase := by rw [hΦbase]
        _ = prod_s.toBase := rfl
    calc
      nested₁_s ≫ₛ groupToBase (G := G) = nested₂_s ≫ₛ prod_s.toBase := hNested_s
      _ = nested₂_s ≫ₛ (onProd_Φ ≫ₛ prod.toBase) := by rw [hOnProdBase]
      _ = (nested₂_s ≫ₛ onProd_Φ) ≫ₛ prod.toBase := (by simp only [cassoc])
  let nested_Φ : StackInGroupoids.Hom nested_s nested :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := prod.toBase)
      nested₁_s (nested₂_s ≫ₛ onProd_Φ) hNested_Φ_base
  have nested_Φ_fst : nested_Φ ≫ₛ nested₁_U = nested₁_s :=
    schemeStackPullbackPair_fst _ _ hNested_Φ_base
  have nested_Φ_snd : nested_Φ ≫ₛ nested₂_U = nested₂_s ≫ₛ onProd_Φ :=
    schemeStackPullbackPair_snd _ _ hNested_Φ_base
  have hNested_U : nested₁_U ≫ₛ groupToBase (G := G) = nested₂_U ≫ₛ prod.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have hNested_Φinv_base : nested₁_U ≫ₛ groupToBase (G := G) =
      (nested₂_U ≫ₛ onProd_Φ_inv) ≫ₛ prod_s.toBase := by
    have hOnProdInvBase : onProd_Φ_inv ≫ₛ prod_s.toBase = prod.toBase := by
      calc
        onProd_Φ_inv ≫ₛ prod_s.toBase
          = onProd_Φ_inv ≫ₛ (pr_s ≫ₛ curve_s.toBase) := rfl
        _ = (onProd_Φ_inv ≫ₛ pr_s) ≫ₛ curve_s.toBase := by simp only [cassoc]
        _ = (pr ≫ₛ Φinv) ≫ₛ curve_s.toBase := by rw [onProd_Φ_inv_snd]
        _ = pr ≫ₛ (Φinv ≫ₛ curve_s.toBase) := by simp only [cassoc]
        _ = pr ≫ₛ curve.toBase := by rw [hΦinvbase]
        _ = prod.toBase := rfl
    calc
      nested₁_U ≫ₛ groupToBase (G := G) = nested₂_U ≫ₛ prod.toBase := hNested_U
      _ = nested₂_U ≫ₛ (onProd_Φ_inv ≫ₛ prod_s.toBase) := by rw [hOnProdInvBase]
      _ = (nested₂_U ≫ₛ onProd_Φ_inv) ≫ₛ prod_s.toBase := (by simp only [cassoc])
  let nested_Φinv : StackInGroupoids.Hom nested nested_s :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := prod_s.toBase)
      nested₁_U (nested₂_U ≫ₛ onProd_Φ_inv) hNested_Φinv_base
  have nested_Φinv_fst : nested_Φinv ≫ₛ nested₁_s = nested₁_U :=
    schemeStackPullbackPair_fst _ _ hNested_Φinv_base
  have nested_Φinv_snd : nested_Φinv ≫ₛ nested₂_s = nested₂_U ≫ₛ onProd_Φ_inv :=
    schemeStackPullbackPair_snd _ _ hNested_Φinv_base
  have nested_Φ_comp_inv : nested_Φ ≫ₛ nested_Φinv =
      Pseudofunctor.StrongTrans.id nested_s.toSchPseudofunctor := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := prod_s.X) (toBase := prod_s.toBase) (G := G)
    · calc
        (nested_Φ ≫ₛ nested_Φinv) ≫ₛ nested₁_s
          = nested_Φ ≫ₛ (nested_Φinv ≫ₛ nested₁_s) := by simp only [cassoc]
        _ = nested_Φ ≫ₛ nested₁_U := by rw [nested_Φinv_fst]
        _ = nested₁_s := nested_Φ_fst
        _ = Pseudofunctor.StrongTrans.id nested_s.toSchPseudofunctor ≫ₛ nested₁_s :=
            (id_comp_s _).symm
    · calc
        (nested_Φ ≫ₛ nested_Φinv) ≫ₛ nested₂_s
          = nested_Φ ≫ₛ (nested_Φinv ≫ₛ nested₂_s) := by simp only [cassoc]
        _ = nested_Φ ≫ₛ (nested₂_U ≫ₛ onProd_Φ_inv) := by rw [nested_Φinv_snd]
        _ = (nested_Φ ≫ₛ nested₂_U) ≫ₛ onProd_Φ_inv := (by simp only [cassoc])
        _ = (nested₂_s ≫ₛ onProd_Φ) ≫ₛ onProd_Φ_inv := by rw [nested_Φ_snd]
        _ = nested₂_s ≫ₛ (onProd_Φ ≫ₛ onProd_Φ_inv) := by simp only [cassoc]
        _ = nested₂_s ≫ₛ Pseudofunctor.StrongTrans.id prod_s.X.toSchPseudofunctor := by
            rw [onProd_Φ_comp_inv]
        _ = nested₂_s := comp_id_s _
        _ = Pseudofunctor.StrongTrans.id nested_s.toSchPseudofunctor ≫ₛ nested₂_s :=
            (id_comp_s _).symm
  have nested_Φinv_comp : nested_Φinv ≫ₛ nested_Φ =
      Pseudofunctor.StrongTrans.id nested.toSchPseudofunctor := by
    apply equivariantLinearization_hbq_action_product_hom_ext
      (X := prod.X) (toBase := prod.toBase) (G := G)
    · calc
        (nested_Φinv ≫ₛ nested_Φ) ≫ₛ nested₁_U
          = nested_Φinv ≫ₛ (nested_Φ ≫ₛ nested₁_U) := by simp only [cassoc]
        _ = nested_Φinv ≫ₛ nested₁_s := by rw [nested_Φ_fst]
        _ = nested₁_U := nested_Φinv_fst
        _ = Pseudofunctor.StrongTrans.id nested.toSchPseudofunctor ≫ₛ nested₁_U :=
            (id_comp_s _).symm
    · calc
        (nested_Φinv ≫ₛ nested_Φ) ≫ₛ nested₂_U
          = nested_Φinv ≫ₛ (nested_Φ ≫ₛ nested₂_U) := by simp only [cassoc]
        _ = nested_Φinv ≫ₛ (nested₂_s ≫ₛ onProd_Φ) := by rw [nested_Φ_snd]
        _ = (nested_Φinv ≫ₛ nested₂_s) ≫ₛ onProd_Φ := (by simp only [cassoc])
        _ = (nested₂_U ≫ₛ onProd_Φ_inv) ≫ₛ onProd_Φ := by rw [nested_Φinv_snd]
        _ = nested₂_U ≫ₛ (onProd_Φ_inv ≫ₛ onProd_Φ) := by simp only [cassoc]
        _ = nested₂_U ≫ₛ Pseudofunctor.StrongTrans.id prod.X.toSchPseudofunctor := by
            rw [onProd_Φ_inv_comp]
        _ = nested₂_U := comp_id_s _
        _ = Pseudofunctor.StrongTrans.id nested.toSchPseudofunctor ≫ₛ nested₂_U :=
            (id_comp_s _).symm
  -- The transported action on `U`.
  let aU : HodgeAtoms.DmStackGroupAction (G := G) U curve.toBase :=
    { smul := onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ
      smul_over := by
        calc
          (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ) ≫ₛ curve.toBase
            = onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ (Φ ≫ₛ curve.toBase) := by
              simp only [cassoc]
          _ = onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ curve_s.toBase := by rw [hΦbase]
          _ = onProd_Φ_inv ≫ₛ prod_s.toBase := by rw [Slice.action.smul_over]
          _ = onProd_Φ_inv ≫ₛ (pr_s ≫ₛ curve_s.toBase) := rfl
          _ = (onProd_Φ_inv ≫ₛ pr_s) ≫ₛ curve_s.toBase := by simp only [cassoc]
          _ = (pr ≫ₛ Φinv) ≫ₛ curve_s.toBase := by rw [onProd_Φ_inv_snd]
          _ = pr ≫ₛ (Φinv ≫ₛ curve_s.toBase) := by simp only [cassoc]
          _ = pr ≫ₛ curve.toBase := by rw [hΦinvbase]
          _ = prod.toBase := rfl
      unitMap := Φinv ≫ₛ Slice.action.unitMap ≫ₛ onProd_Φ
      unitMap_fst := by
        calc
          (Φinv ≫ₛ Slice.action.unitMap ≫ₛ onProd_Φ) ≫ₛ actFst (G := G) curve.toBase
            = Φinv ≫ₛ Slice.action.unitMap ≫ₛ (onProd_Φ ≫ₛ actFst (G := G) curve.toBase) := by
              simp only [cassoc]
          _ = Φinv ≫ₛ Slice.action.unitMap ≫ₛ actFst (G := G) curve_s.toBase := by
              rw [onProd_Φ_fst]
          _ = Φinv ≫ₛ unit₁ := by rw [Slice.action.unitMap_fst]
          _ = Φinv ≫ₛ (curve_s.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G]))) := rfl
          _ = (Φinv ≫ₛ curve_s.toBase) ≫ₛ schemeStackMap ((Over.forget S).map (η[G])) :=
              by simp only [cassoc]
          _ = curve.toBase ≫ₛ schemeStackMap ((Over.forget S).map (η[G])) := by
              rw [hΦinvbase]
      unitMap_snd := by
        calc
          (Φinv ≫ₛ Slice.action.unitMap ≫ₛ onProd_Φ) ≫ₛ pr
            = Φinv ≫ₛ Slice.action.unitMap ≫ₛ (onProd_Φ ≫ₛ pr) := by simp only [cassoc]
          _ = Φinv ≫ₛ Slice.action.unitMap ≫ₛ (pr_s ≫ₛ Φ) := by rw [onProd_Φ_snd]
          _ = Φinv ≫ₛ (Slice.action.unitMap ≫ₛ pr_s) ≫ₛ Φ := by simp only [cassoc]
          _ = Φinv ≫ₛ Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ Φ := by
              rw [Slice.action.unitMap_snd]
          _ = (Φinv ≫ₛ Φ) := by rw [id_comp_s]
          _ = Pseudofunctor.StrongTrans.id U.toSchPseudofunctor := hΦinvcomp
      one_smul := by
        calc
          (Φinv ≫ₛ Slice.action.unitMap ≫ₛ onProd_Φ) ≫ₛ
              (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ)
            = Φinv ≫ₛ Slice.action.unitMap ≫ₛ
                ((onProd_Φ ≫ₛ onProd_Φ_inv) ≫ₛ Slice.action.smul ≫ₛ Φ) := by
              simp only [cassoc]
          _ = Φinv ≫ₛ Slice.action.unitMap ≫ₛ
                (Pseudofunctor.StrongTrans.id prod_s.X.toSchPseudofunctor ≫ₛ
                  Slice.action.smul ≫ₛ Φ) := by rw [onProd_Φ_comp_inv]
          _ = Φinv ≫ₛ Slice.action.unitMap ≫ₛ Slice.action.smul ≫ₛ Φ := by rw [id_comp_s]
          _ = Φinv ≫ₛ (Slice.action.unitMap ≫ₛ Slice.action.smul) ≫ₛ Φ := by simp only [cassoc]
          _ = Φinv ≫ₛ Pseudofunctor.StrongTrans.id U_s.toSchPseudofunctor ≫ₛ Φ := by
              rw [Slice.action.one_smul]
          _ = Φinv ≫ₛ Φ := by rw [id_comp_s]
          _ = Pseudofunctor.StrongTrans.id U.toSchPseudofunctor := hΦinvcomp
      schemeProdCompare := Slice.action.schemeProdCompare
      schemeProdCompare_fst := Slice.action.schemeProdCompare_fst
      schemeProdCompare_snd := Slice.action.schemeProdCompare_snd
      mulStack := Slice.action.mulStack
      mulStack_eq_monoidal := Slice.action.mulStack_eq_monoidal
      mulStack_over := Slice.action.mulStack_over
      mulWhisker := k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ onProd_Φ
      mulWhisker_fst := by
        calc
          (k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ onProd_Φ) ≫ₛ
              actFst (G := G) curve.toBase
            = k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ
                (onProd_Φ ≫ₛ actFst (G := G) curve.toBase) := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ
                actFst (G := G) curve_s.toBase := by rw [onProd_Φ_fst]
          _ = k3_Φ_inv ≫ₛ trip₁ ≫ₛ Slice.action.mulStack := by
              rw [Slice.action.mulWhisker_fst]
          _ = (k3_Φ_inv ≫ₛ trip₁) ≫ₛ Slice.action.mulStack := (by simp only [cassoc])
          _ = trip₁_U ≫ₛ Slice.action.mulStack := by rw [k3_Φ_inv_fst]
      mulWhisker_snd := by
        calc
          (k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ onProd_Φ) ≫ₛ pr
            = k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ (onProd_Φ ≫ₛ pr) := by
              simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ (pr_s ≫ₛ Φ) := by rw [onProd_Φ_snd]
          _ = k3_Φ_inv ≫ₛ (Slice.action.mulWhisker ≫ₛ pr_s) ≫ₛ Φ := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ trip₂ ≫ₛ Φ := by rw [Slice.action.mulWhisker_snd]
          _ = (k3_Φ_inv ≫ₛ trip₂) ≫ₛ Φ := (by simp only [cassoc])
          _ = (trip₂_U ≫ₛ Φinv) ≫ₛ Φ := by rw [k3_Φ_inv_snd]
          _ = trip₂_U ≫ₛ (Φinv ≫ₛ Φ) := by simp only [cassoc]
          _ = trip₂_U ≫ₛ Pseudofunctor.StrongTrans.id U.toSchPseudofunctor := by
              rw [hΦinvcomp]
          _ = trip₂_U := comp_id_s _
      actWhisker := nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ onProd_Φ
      actWhisker_fst := by
        calc
          (nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ onProd_Φ) ≫ₛ
              actFst (G := G) curve.toBase
            = nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ
                (onProd_Φ ≫ₛ actFst (G := G) curve.toBase) := by simp only [cassoc]
          _ = nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ
                actFst (G := G) curve_s.toBase := by rw [onProd_Φ_fst]
          _ = nested_Φinv ≫ₛ nested₁_s := by rw [Slice.action.actWhisker_fst]
          _ = nested₁_U := nested_Φinv_fst
      actWhisker_snd := by
        calc
          (nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ onProd_Φ) ≫ₛ pr
            = nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ (onProd_Φ ≫ₛ pr) := by
              simp only [cassoc]
          _ = nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ (pr_s ≫ₛ Φ) := by rw [onProd_Φ_snd]
          _ = nested_Φinv ≫ₛ (Slice.action.actWhisker ≫ₛ pr_s) ≫ₛ Φ := by simp only [cassoc]
          _ = nested_Φinv ≫ₛ (nested₂_s ≫ₛ Slice.action.smul) ≫ₛ Φ := by
              rw [Slice.action.actWhisker_snd]
          _ = (nested_Φinv ≫ₛ nested₂_s) ≫ₛ Slice.action.smul ≫ₛ Φ := by simp only [cassoc]
          _ = (nested₂_U ≫ₛ onProd_Φ_inv) ≫ₛ Slice.action.smul ≫ₛ Φ := by
              rw [nested_Φinv_snd]
          _ = nested₂_U ≫ₛ (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ) := by simp only [cassoc]
      assoc := k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ
      assoc_fst := by
        calc
          (k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ nested₁_U
            = k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ (nested_Φ ≫ₛ nested₁_U) := by
              simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested₁_s := by rw [nested_Φ_fst]
          _ = k3_Φ_inv ≫ₛ trip₁ ≫ₛ sq₁ := by rw [Slice.action.assoc_fst]
          _ = (k3_Φ_inv ≫ₛ trip₁) ≫ₛ sq₁ := (by simp only [cassoc])
          _ = trip₁_U ≫ₛ sq₁ := by rw [k3_Φ_inv_fst]
      assoc_snd_fst := by
        have hNested : (k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ nested₂_U =
            k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ := by
          calc
            (k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ nested₂_U
              = k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ (nested_Φ ≫ₛ nested₂_U) := by
                simp only [cassoc]
            _ = k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ (nested₂_s ≫ₛ onProd_Φ) := by
                rw [nested_Φ_snd]
            _ = k3_Φ_inv ≫ₛ (Slice.action.assoc ≫ₛ nested₂_s) ≫ₛ onProd_Φ := by
                simp only [cassoc]
            _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ := by rw [asnd]
        calc
          ((k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ nested₂_U) ≫ₛ
              actFst (G := G) curve.toBase
            = (k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ) ≫ₛ
                actFst (G := G) curve.toBase := by rw [hNested]
          _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ
                (onProd_Φ ≫ₛ actFst (G := G) curve.toBase) := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ
                actFst (G := G) curve_s.toBase := by rw [onProd_Φ_fst]
          _ = k3_Φ_inv ≫ₛ trip₁ ≫ₛ sq₂ := by rw [Slice.action.faceDrop_fst]
          _ = (k3_Φ_inv ≫ₛ trip₁) ≫ₛ sq₂ := (by simp only [cassoc])
          _ = trip₁_U ≫ₛ sq₂ := by rw [k3_Φ_inv_fst]
      assoc_snd_snd := by
        have hNested : (k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ nested₂_U =
            k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ := by
          calc
            (k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ nested₂_U
              = k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ (nested_Φ ≫ₛ nested₂_U) := by
                simp only [cassoc]
            _ = k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ (nested₂_s ≫ₛ onProd_Φ) := by
                rw [nested_Φ_snd]
            _ = k3_Φ_inv ≫ₛ (Slice.action.assoc ≫ₛ nested₂_s) ≫ₛ onProd_Φ := by
                simp only [cassoc]
            _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ := by rw [asnd]
        calc
          ((k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ nested₂_U) ≫ₛ pr
            = (k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ) ≫ₛ pr := by rw [hNested]
          _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ (onProd_Φ ≫ₛ pr) := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ (pr_s ≫ₛ Φ) := by rw [onProd_Φ_snd]
          _ = k3_Φ_inv ≫ₛ (Slice.action.faceDrop ≫ₛ pr_s) ≫ₛ Φ := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ trip₂ ≫ₛ Φ := by rw [Slice.action.faceDrop_snd]
          _ = (k3_Φ_inv ≫ₛ trip₂) ≫ₛ Φ := (by simp only [cassoc])
          _ = (trip₂_U ≫ₛ Φinv) ≫ₛ Φ := by rw [k3_Φ_inv_snd]
          _ = trip₂_U ≫ₛ (Φinv ≫ₛ Φ) := by simp only [cassoc]
          _ = trip₂_U ≫ₛ Pseudofunctor.StrongTrans.id U.toSchPseudofunctor := by
              rw [hΦinvcomp]
          _ = trip₂_U := comp_id_s _
      mul_smul := by
        calc
          (k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ onProd_Φ) ≫ₛ
              (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ)
            = k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ
                ((onProd_Φ ≫ₛ onProd_Φ_inv) ≫ₛ Slice.action.smul ≫ₛ Φ) := by
              simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ
                (Pseudofunctor.StrongTrans.id prod_s.X.toSchPseudofunctor ≫ₛ
                  Slice.action.smul ≫ₛ Φ) := by rw [onProd_Φ_comp_inv]
          _ = k3_Φ_inv ≫ₛ Slice.action.mulWhisker ≫ₛ Slice.action.smul ≫ₛ Φ := by rw [id_comp_s]
          _ = k3_Φ_inv ≫ₛ (Slice.action.mulWhisker ≫ₛ Slice.action.smul) ≫ₛ Φ := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ
                ((Slice.action.assoc ≫ₛ Slice.action.actWhisker) ≫ₛ Slice.action.smul) ≫ₛ Φ := by
              rw [Slice.action.mul_smul]
          _ = ((k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ
                (nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ onProd_Φ)) ≫ₛ
                (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ) := by
              calc
                k3_Φ_inv ≫ₛ ((Slice.action.assoc ≫ₛ Slice.action.actWhisker) ≫ₛ
                    Slice.action.smul) ≫ₛ Φ
                  = k3_Φ_inv ≫ₛ (Slice.action.assoc ≫ₛ
                      (Slice.action.actWhisker ≫ₛ (Slice.action.smul ≫ₛ Φ))) := by
                    simp only [cassoc]
                _ = k3_Φ_inv ≫ₛ (Slice.action.assoc ≫ₛ
                      ((nested_Φ ≫ₛ nested_Φinv) ≫ₛ
                        (Slice.action.actWhisker ≫ₛ
                          ((onProd_Φ ≫ₛ onProd_Φ_inv) ≫ₛ
                            (Slice.action.smul ≫ₛ Φ))))) := by
                    rw [nested_Φ_comp_inv, onProd_Φ_comp_inv]
                    simp only [id_comp_s]
                _ = ((k3_Φ_inv ≫ₛ Slice.action.assoc ≫ₛ nested_Φ) ≫ₛ
                      (nested_Φinv ≫ₛ Slice.action.actWhisker ≫ₛ onProd_Φ)) ≫ₛ
                      (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ) := by
                    simp only [cassoc]
      faceDrop := k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ
      faceDrop_fst := by
        calc
          (k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ) ≫ₛ
              actFst (G := G) curve.toBase
            = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ
                (onProd_Φ ≫ₛ actFst (G := G) curve.toBase) := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ
                actFst (G := G) curve_s.toBase := by rw [onProd_Φ_fst]
          _ = k3_Φ_inv ≫ₛ trip₁ ≫ₛ sq₂ := by rw [Slice.action.faceDrop_fst]
          _ = (k3_Φ_inv ≫ₛ trip₁) ≫ₛ sq₂ := (by simp only [cassoc])
          _ = trip₁_U ≫ₛ sq₂ := by rw [k3_Φ_inv_fst]
      faceDrop_snd := by
        calc
          (k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ onProd_Φ) ≫ₛ pr
            = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ (onProd_Φ ≫ₛ pr) := by
              simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ Slice.action.faceDrop ≫ₛ (pr_s ≫ₛ Φ) := by rw [onProd_Φ_snd]
          _ = k3_Φ_inv ≫ₛ (Slice.action.faceDrop ≫ₛ pr_s) ≫ₛ Φ := by simp only [cassoc]
          _ = k3_Φ_inv ≫ₛ trip₂ ≫ₛ Φ := by rw [Slice.action.faceDrop_snd]
          _ = (k3_Φ_inv ≫ₛ trip₂) ≫ₛ Φ := (by simp only [cassoc])
          _ = (trip₂_U ≫ₛ Φinv) ≫ₛ Φ := by rw [k3_Φ_inv_snd]
          _ = trip₂_U ≫ₛ (Φinv ≫ₛ Φ) := by simp only [cassoc]
          _ = trip₂_U ≫ₛ Pseudofunctor.StrongTrans.id U.toSchPseudofunctor := by
              rw [hΦinvcomp]
          _ = trip₂_U := comp_id_s _ }
  -- The equivariant projection on `U`.
  let m : HodgeAtoms.EquivariantDmStackMorphism U M.X curve.toBase M.toBase π aU aM :=
    { overBase := rfl
      onProduct := onProd_Φ_inv ≫ₛ onProd_π
      onProduct_fst := by
        calc
          (onProd_Φ_inv ≫ₛ onProd_π) ≫ₛ actFst (G := G) M.toBase
            = onProd_Φ_inv ≫ₛ (onProd_π ≫ₛ actFst (G := G) M.toBase) := by simp only [cassoc]
          _ = onProd_Φ_inv ≫ₛ actFst (G := G) curve_s.toBase := by rw [onProd_π_fst]
          _ = actFst (G := G) curve.toBase := onProd_Φ_inv_fst
      onProduct_snd := by
        calc
          (onProd_Φ_inv ≫ₛ onProd_π) ≫ₛ pr_M
            = onProd_Φ_inv ≫ₛ (onProd_π ≫ₛ pr_M) := by simp only [cassoc]
          _ = onProd_Φ_inv ≫ₛ (pr_s ≫ₛ π_s) := by rw [onProd_π_snd]
          _ = (onProd_Φ_inv ≫ₛ pr_s) ≫ₛ π_s := by simp only [cassoc]
          _ = (pr ≫ₛ Φinv) ≫ₛ π_s := by rw [onProd_Φ_inv_snd]
          _ = pr ≫ₛ (Φinv ≫ₛ π_s) := by simp only [cassoc]
          _ = pr ≫ₛ π := by rw [hΦinvπ]
      smul_hom := by
        calc
          aU.smul ≫ₛ π = (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ) ≫ₛ π := rfl
          _ = onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ (Φ ≫ₛ π) := by simp only [cassoc]
          _ = onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ π_s := by rw [hΦπ]
          _ = onProd_Φ_inv ≫ₛ onProd_π ≫ₛ aM.smul := by
              rw [Slice.projection.smul_hom]
          _ = (onProd_Φ_inv ≫ₛ onProd_π) ≫ₛ aM.smul := (by simp only [cassoc]) }
  have pkg_smul_fst_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G curve).X.toSchPseudofunctor.obj V),
      (((aU.smul.app V).toFunctor.obj z).fst =
        (aM.smul.app V).toFunctor.obj ((m.onProduct.app V).toFunctor.obj z)) := by
    intro V z
    exact Slice.smul_fst_coord V ((onProd_Φ_inv.app V).toFunctor.obj z)
  have pkg_smul_snd_coord : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (HodgeAtoms.Stack.groupSchemeActionProduct G curve).X.toSchPseudofunctor.obj V),
      (((aU.smul.app V).toFunctor.obj z).snd = (z.snd).snd) := by
    intro V z
    exact Slice.smul_snd_coord V ((onProd_Φ_inv.app V).toFunctor.obj z)
  -- Fields of the package.
  refine
    { action := aU
      projection := m
      smul_rho := by
        calc
          aU.smul ≫ₛ ρ = (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ) ≫ₛ ρ := rfl
          _ = onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ (Φ ≫ₛ ρ) := by simp only [cassoc]
          _ = onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ ρ_s := by rw [hΦρ]
          _ = onProd_Φ_inv ≫ₛ pr_s ≫ₛ ρ_s := by rw [Slice.smul_snd]
          _ = (onProd_Φ_inv ≫ₛ pr_s) ≫ₛ ρ_s := (by simp only [cassoc])
          _ = (pr ≫ₛ Φinv) ≫ₛ ρ_s := by rw [onProd_Φ_inv_snd]
          _ = pr ≫ₛ (Φinv ≫ₛ ρ_s) := by simp only [cassoc]
          _ = pr ≫ₛ ρ := by rw [hΦinvρ]
      smul_fst_coord := pkg_smul_fst_coord
      smul_snd_coord := pkg_smul_snd_coord
      smul_iso := by
        intro V z
        obtain ⟨hS, hslice⟩ :=
          Slice.smul_iso V ((onProd_Φ_inv.app V).toFunctor.obj z)
        have hslice' : (((Slice.action.smul.app V).toFunctor.obj
              ((onProd_Φ_inv.app V).toFunctor.obj z))).iso.hom ≫
              eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
                (Slice.smul_snd_coord V ((onProd_Φ_inv.app V).toFunctor.obj z))) =
            eqToHom hS ≫
              (((Φinv.app V).toFunctor.obj (z.snd))).iso.hom := hslice
        rw [hPhiInvIso V (z.snd)] at hslice'
        have hs2 : (((Slice.action.smul.app V).toFunctor.obj
              ((onProd_Φ_inv.app V).toFunctor.obj z))).fst =
            (aM.smul.app V).toFunctor.obj ((m.onProduct.app V).toFunctor.obj z) :=
          Slice.smul_fst_coord V _
        have h_eq : (p_strict.app V).toFunctor.obj
            ((aM.smul.app V).toFunctor.obj ((m.onProduct.app V).toFunctor.obj z)) =
            (p_strict.app V).toFunctor.obj (z.snd).fst :=
          (congrArg (fun a => (p_strict.app V).toFunctor.obj a) hs2.symm).trans hS
        refine ⟨h_eq, ?_⟩
        show eqToHom (congrArg (fun a => (p.app V).toFunctor.obj a)
              (pkg_smul_fst_coord V z).symm) ≫
              (((Φ.app V).toFunctor.obj
                (((Slice.action.smul.app V).toFunctor.obj
                  ((onProd_Φ_inv.app V).toFunctor.obj z)))).iso.hom) ≫
              eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c)
                (pkg_smul_snd_coord V z)) = _
        rw [hPhiHom V (((Slice.action.smul.app V).toFunctor.obj
            ((onProd_Φ_inv.app V).toFunctor.obj z)))]
        simp only [Category.assoc]
        rw [show (congrArg (fun c => (q.app V).toFunctor.obj c) (pkg_smul_snd_coord V z)) =
            congrArg (fun c => (q.app V).toFunctor.obj c)
              (Slice.smul_snd_coord V ((onProd_Φ_inv.app V).toFunctor.obj z)) from
            proof_irrel _ _, hslice']
        simp only [← Category.assoc]
        rw [show (congrArg (fun a => (p.app V).toFunctor.obj a) (pkg_smul_fst_coord V z).symm) =
            congrArg (fun a => (p.app V).toFunctor.obj a) hs2.symm from
            proof_irrel _ _]
        have eE1 : eqToHom (congrArg (fun a => (p.app V).toFunctor.obj a) hs2.symm) =
            (p.app V).toFunctor.map (eqToHom hs2.symm) :=
          (eqToHom_map _ hs2.symm).symm
        rw [eE1, (ψ.hom.as.app V).toNatTrans.naturality (eqToHom hs2.symm),
          eqToHom_map (p_strict.app V).toFunctor hs2.symm]
        have hcast_comp :
            ((ψ.hom.as.app V).toNatTrans.app
                ((aM.smul.app V).toFunctor.obj ((m.onProduct.app V).toFunctor.obj z)) ≫
              eqToHom (congrArg (fun a => (p_strict.app V).toFunctor.obj a) hs2.symm)) ≫
              eqToHom hS =
            (ψ.hom.as.app V).toNatTrans.app
                ((aM.smul.app V).toFunctor.obj ((m.onProduct.app V).toFunctor.obj z)) ≫
              eqToHom h_eq := by
          rw [Category.assoc]
          rw [eqToHom_trans]
        rw [hcast_comp]
      sections := fun s γ => by
        obtain ⟨σ_s, sec_s, hσfst, hσsnd, hσiso⟩ :=
          twoFiberProductSlice_section (S := S) (G := G) (M := M) (B := B) (C := C)
            p_strict q aM hp_inv s γ
        let σ : StackInGroupoids.Hom M.X U := σ_s ≫ₛ Φ
        let onProd_σ : StackInGroupoids.Hom prod_M.X prod.X :=
          sec_s.onProduct ≫ₛ onProd_Φ
        have hσover : σ ≫ₛ curve.toBase = M.toBase := by
          calc σ ≫ₛ curve.toBase = (σ_s ≫ₛ Φ) ≫ₛ curve.toBase := rfl
            _ = σ_s ≫ₛ (Φ ≫ₛ curve.toBase) := by simp only [cassoc]
            _ = σ_s ≫ₛ curve_s.toBase := by rw [hΦbase]
            _ = M.toBase := sec_s.overBase
        have hσprod_fst : onProd_σ ≫ₛ actFst (G := G) curve.toBase = actFst (G := G) M.toBase := by
          calc (sec_s.onProduct ≫ₛ onProd_Φ) ≫ₛ actFst (G := G) curve.toBase
              = sec_s.onProduct ≫ₛ (onProd_Φ ≫ₛ actFst (G := G) curve.toBase) := by
                simp only [cassoc]
            _ = sec_s.onProduct ≫ₛ actFst (G := G) curve_s.toBase := by rw [onProd_Φ_fst]
            _ = actFst (G := G) M.toBase := sec_s.onProduct_fst
        have hσprod_snd : onProd_σ ≫ₛ pr = pr_M ≫ₛ σ := by
          calc (sec_s.onProduct ≫ₛ onProd_Φ) ≫ₛ pr
              = sec_s.onProduct ≫ₛ (onProd_Φ ≫ₛ pr) := by simp only [cassoc]
            _ = sec_s.onProduct ≫ₛ (pr_s ≫ₛ Φ) := by rw [onProd_Φ_snd]
            _ = (sec_s.onProduct ≫ₛ pr_s) ≫ₛ Φ := by simp only [cassoc]
            _ = (pr_M ≫ₛ σ_s) ≫ₛ Φ := by rw [sec_s.onProduct_snd]
            _ = pr_M ≫ₛ (σ_s ≫ₛ Φ) := by simp only [cassoc]
        have hσsmul : aM.smul ≫ₛ σ = onProd_σ ≫ₛ aU.smul := by
          calc aM.smul ≫ₛ σ
              = (aM.smul ≫ₛ σ_s) ≫ₛ Φ := by
                calc aM.smul ≫ₛ σ = aM.smul ≫ₛ (σ_s ≫ₛ Φ) := rfl
                  _ = (aM.smul ≫ₛ σ_s) ≫ₛ Φ := (cassoc _ _ _).symm
            _ = (sec_s.onProduct ≫ₛ Slice.action.smul) ≫ₛ Φ := by rw [sec_s.smul_hom]
            _ = sec_s.onProduct ≫ₛ (Slice.action.smul ≫ₛ Φ) := cassoc _ _ _
            _ = onProd_σ ≫ₛ aU.smul := by
                change sec_s.onProduct ≫ₛ (Slice.action.smul ≫ₛ Φ) =
                  (sec_s.onProduct ≫ₛ onProd_Φ) ≫ₛ
                    (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ)
                symm
                calc (sec_s.onProduct ≫ₛ onProd_Φ) ≫ₛ
                      (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ)
                    = sec_s.onProduct ≫ₛ
                        (onProd_Φ ≫ₛ (onProd_Φ_inv ≫ₛ Slice.action.smul ≫ₛ Φ)) :=
                        cassoc _ _ _
                  _ = sec_s.onProduct ≫ₛ
                        ((onProd_Φ ≫ₛ onProd_Φ_inv) ≫ₛ (Slice.action.smul ≫ₛ Φ)) := by
                        rw [← cassoc onProd_Φ onProd_Φ_inv (Slice.action.smul ≫ₛ Φ)]
                  _ = sec_s.onProduct ≫ₛ
                        (Pseudofunctor.StrongTrans.id prod_s.X.toSchPseudofunctor ≫ₛ
                          (Slice.action.smul ≫ₛ Φ)) := by rw [onProd_Φ_comp_inv]
                  _ = sec_s.onProduct ≫ₛ (Slice.action.smul ≫ₛ Φ) := by rw [id_comp_s]
        let sec : HodgeAtoms.EquivariantDmStackMorphism M.X U M.toBase curve.toBase σ aM aU :=
          { overBase := hσover
            onProduct := onProd_σ
            onProduct_fst := hσprod_fst
            onProduct_snd := hσprod_snd
            smul_hom := hσsmul }
        refine ⟨σ, sec, ?_, ?_, ?_⟩
        · calc σ ≫ₛ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
              = (σ_s ≫ₛ Φ) ≫ₛ π := rfl
            _ = σ_s ≫ₛ (Φ ≫ₛ π) := by simp only [cassoc]
            _ = σ_s ≫ₛ π_s := by rw [hΦπ]
            _ = Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor := hσfst
        · calc σ ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
              = (σ_s ≫ₛ Φ) ≫ₛ ρ := rfl
            _ = σ_s ≫ₛ (Φ ≫ₛ ρ) := by simp only [cassoc]
            _ = σ_s ≫ₛ ρ_s := by rw [hΦρ]
            _ = p_strict ≫ₛ s := hσsnd
        · intro V x
          have hσx_fst : ((σ_s.app V).toFunctor.obj x).fst = x :=
            Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) hσfst) x
          have hσx_snd : ((σ_s.app V).toFunctor.obj x).snd =
              (s.app V).toFunctor.obj ((p_strict.app V).toFunctor.obj x) :=
            Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) hσsnd) x
          have hσ_fst : ((σ.app V).toFunctor.obj x).fst = x := by
            change (((Φ.app V).toFunctor.obj
              ((σ_s.app V).toFunctor.obj x))).fst = x
            rw [twoFiberProductChangeLeft_app_obj_fst q ψ V ((σ_s.app V).toFunctor.obj x)]
            exact hσx_fst
          have hσ_snd : ((σ.app V).toFunctor.obj x).snd =
              (s.app V).toFunctor.obj ((p_strict.app V).toFunctor.obj x) := by
            change (((Φ.app V).toFunctor.obj
              ((σ_s.app V).toFunctor.obj x))).snd = _
            rw [twoFiberProductChangeLeft_app_obj_snd q ψ V ((σ_s.app V).toFunctor.obj x)]
            exact hσx_snd
          refine ⟨hσ_fst, hσ_snd, ?_⟩
          have hΦiso : ((σ.app V).toFunctor.obj x).iso.hom =
              (ψ.hom.as.app V).toNatTrans.app
                  ((σ_s.app V).toFunctor.obj x).fst ≫
                ((σ_s.app V).toFunctor.obj x).iso.hom := by
            change (((Φ.app V).toFunctor.obj
              ((σ_s.app V).toFunctor.obj x))).iso.hom = _
            exact hPhiHom V ((σ_s.app V).toFunctor.obj x)
          have hψheq : HEq
              ((ψ.hom.as.app V).toNatTrans.app
                ((σ_s.app V).toFunctor.obj x).fst)
              ((ψ.hom.as.app V).toNatTrans.app x) := by
            have nat_heq : ∀ {a b : ↑(M.X.toSchPseudofunctor.obj V)} (h : a = b),
                HEq ((ψ.hom.as.app V).toNatTrans.app a)
                  ((ψ.hom.as.app V).toNatTrans.app b) := by
              intro a b h
              cases h
              exact HEq.refl _
            exact nat_heq hσx_fst
          have heq1 : (p.app V).toFunctor.obj ((σ_s.app V).toFunctor.obj x).fst =
              (p.app V).toFunctor.obj x :=
            congrArg (fun z => (p.app V).toFunctor.obj z) hσx_fst
          have heq2 : (p_strict.app V).toFunctor.obj ((σ_s.app V).toFunctor.obj x).fst =
              (p_strict.app V).toFunctor.obj x :=
            congrArg (fun z => (p_strict.app V).toFunctor.obj z) hσx_fst
          have heq3 : (q.app V).toFunctor.obj ((σ_s.app V).toFunctor.obj x).snd =
              (q.app V).toFunctor.obj
                ((s.app V).toFunctor.obj ((p_strict.app V).toFunctor.obj x)) :=
            congrArg (fun z => (q.app V).toFunctor.obj z) hσx_snd
          exact (heq_of_eq hΦiso).trans
            (CategoryTheory.heq_comp heq1 heq2 heq3 hψheq (hσiso V x).2.2) }


noncomputable abbrev twoFiberProductActionOfStrictInvariant
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p_strict)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) :
    HodgeAtoms.DmStackGroupAction (G := G)
      (HodgeAtoms.Stack.twoFibreProductStack p q)
      (Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase) :=
  (twoFiberProductActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
    p p_strict q ψ aM hp_inv).action

/-- The canonical equivariant projection to `M` extracted from the action package. -/
noncomputable abbrev twoFiberProductProjectionOfStrictInvariant
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p_strict)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : Pseudofunctor.StrongTrans.vcomp aM.smul p_strict =
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M) p_strict) :
    HodgeAtoms.EquivariantDmStackMorphism
      (HodgeAtoms.Stack.twoFibreProductStack p q) M.X
      (Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) M.toBase)
      M.toBase
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q)
      (twoFiberProductActionOfStrictInvariant p p_strict q ψ aM hp_inv) aM :=
  (twoFiberProductActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
    p p_strict q ψ aM hp_inv).projection

/-- Existence of the 2-fibre-product action, its equivariant projection, the strict
projection formula and the object-level structure-isomorphism formula. -/
theorem exists_twoFiberProduct_action_of_strict_invariant
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p_strict)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : aM.smul ≫ₛ p_strict =
      HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M ≫ₛ p_strict) :
    let U := HodgeAtoms.Stack.twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
    let curve : StackOver S := ⟨U, π ≫ₛ M.toBase⟩
    let pr := HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G curve
    ∃ (aU : HodgeAtoms.DmStackGroupAction (G := G) U curve.toBase)
      (m : HodgeAtoms.EquivariantDmStackMorphism U M.X curve.toBase M.toBase π aU aM),
      aU.smul ≫ₛ ρ = pr ≫ₛ ρ ∧
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
         (z : (HodgeAtoms.Stack.groupSchemeActionProduct G curve).X.toSchPseudofunctor.obj V),
        let u := z.snd
        let zM := (m.onProduct.app V).toFunctor.obj z
        let yM := (aM.smul.app V).toFunctor.obj zM
        ∃ h_eq : (p_strict.app V).toFunctor.obj yM =
            (p_strict.app V).toFunctor.obj u.fst,
          HEq ((aU.smul.app V).toFunctor.obj z).iso.hom
            ((ψ.hom.as.app V).toNatTrans.app yM ≫ eqToHom h_eq ≫
              (ψ.inv.as.app V).toNatTrans.app u.fst ≫ u.iso.hom)) := by
  classical
  let P := twoFiberProductActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
    p p_strict q ψ aM hp_inv
  refine ⟨P.action, P.projection, P.smul_rho, ?_⟩
  intro V z
  obtain ⟨h_eq, hm⟩ := P.smul_iso V z
  refine ⟨h_eq, ?_⟩
  let y := (P.action.smul.app V).toFunctor.obj z
  let h1 : (p.app V).toFunctor.obj
        ((aM.smul.app V).toFunctor.obj ((P.projection.onProduct.app V).toFunctor.obj z)) =
      (p.app V).toFunctor.obj y.fst :=
    congrArg (fun a => (p.app V).toFunctor.obj a) (P.smul_fst_coord V z).symm
  let h2 : (q.app V).toFunctor.obj y.snd =
      (q.app V).toFunctor.obj ((z.snd).snd) :=
    congrArg (fun c => (q.app V).toFunctor.obj c) (P.smul_snd_coord V z)
  exact twoFiberProduct_heq_of_eqToHom_comp h1 h2 hm

/-- Existence of an equivariant lift of any section of `q` to the 2-fibre product, with
the strict projection formulas and the object-level structure-isomorphism formula. -/
theorem exists_twoFiberProduct_equivariant_section
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    (p p_strict : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p_strict)
    (aM : HodgeAtoms.DmStackGroupAction (G := G) M.X M.toBase)
    (hp_inv : aM.smul ≫ₛ p_strict =
      HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor G M ≫ₛ p_strict)
    (s : StackInGroupoids.Hom B C)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := B.toSchPseudofunctor) (G := B.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) (s ≫ₛ q)) :
    let U := HodgeAtoms.Stack.twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let curve : StackOver S := ⟨U, π ≫ₛ M.toBase⟩
    let aU := twoFiberProductActionOfStrictInvariant p p_strict q ψ aM hp_inv
    ∃ (σ : StackInGroupoids.Hom M.X U)
      (_sec : HodgeAtoms.EquivariantDmStackMorphism M.X U
        M.toBase curve.toBase σ aM aU),
      σ ≫ₛ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q =
          Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ∧
      σ ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q = p_strict ≫ₛ s ∧
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj V),
        ∃ (_hfst : ((σ.app V).toFunctor.obj x).fst = x)
          (_hsnd : ((σ.app V).toFunctor.obj x).snd =
            ((s.app V).toFunctor.obj ((p_strict.app V).toFunctor.obj x))),
          HEq ((σ.app V).toFunctor.obj x).iso.hom
            ((ψ.hom.as.app V).toNatTrans.app x ≫
              (γ.hom.as.app V).toNatTrans.app
                ((p_strict.app V).toFunctor.obj x)) := by
  classical
  exact (twoFiberProductActionPackage (S := S) (G := G) (M := M) (B := B) (C := C)
    p p_strict q ψ aM hp_inv).sections s γ


end HodgeAtoms

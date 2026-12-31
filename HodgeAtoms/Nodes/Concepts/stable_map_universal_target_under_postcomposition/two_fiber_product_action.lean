module

public meta import HodgeAtoms.Blueprint.Attr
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

/-- Extensionality for strong transformations into a 2-fiber product of pseudofunctors:
two maps agreeing on both projections and on the structure isomorphisms agree. -/
theorem twoFiberProduct_hom_ext {F G H K : SchPseudofunctor.{u}}
    {α : F ⟶ H} {β : G ⟶ H}
    {φ ψ : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β}
    (h₁ : φ ≫ₛ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β =
      ψ ≫ₛ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)
    (h₂ : φ ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β =
      ψ ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β)
    (hiso : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj V),
      HEq ((φ.app V).toFunctor.obj k).iso.hom
        ((ψ.app V).toFunctor.obj k).iso.hom) :
    φ = ψ := by
  have hobj : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj V),
      (φ.app V).toFunctor.obj k = (ψ.app V).toFunctor.obj k := by
    intro V k
    set x : CategoryTheory.Limits.CategoricalPullback
      (α.app V).toFunctor (β.app V).toFunctor := (φ.app V).toFunctor.obj k
    set y : CategoryTheory.Limits.CategoricalPullback
      (α.app V).toFunctor (β.app V).toFunctor := (ψ.app V).toFunctor.obj k
    have h1 : x.fst = y.fst :=
      Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) h₁) k
    have h2 : x.snd = y.snd :=
      Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) h₂) k
    have hix : HEq x.iso.hom y.iso.hom := hiso V k
    rcases x with ⟨xf, xs, xi⟩
    rcases y with ⟨yf, ys, yi⟩
    dsimp only at h1 h2 hix ⊢
    subst h1
    subst h2
    apply congrArg (fun e => (⟨xf, xs, e⟩ : CategoryTheory.Limits.CategoricalPullback
      (α.app V).toFunctor (β.app V).toFunctor))
    exact Iso.ext (eq_of_heq hix)
  have cp_hom_heq : ∀ {X : LocallyDiscrete Scheme.{u}ᵒᵖ}
      {x x' y y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj X},
      x = x' → y = y' → (f : x ⟶ y) → (g : x' ⟶ y') →
      HEq f.fst g.fst → HEq f.snd g.snd → HEq f g := by
    intro X x x' y y' hx hy f g hf hg
    subst hx
    subst hy
    exact heq_of_eq (CategoryTheory.Limits.CategoricalPullback.hom_ext
      (eq_of_heq hf) (eq_of_heq hg))
  apply cat_strongTrans_ext
  · intro V
    apply Cat.Hom.ext
    apply Functor.hext (hobj V)
    intro y y' f
    exact cp_hom_heq (hobj V y) (hobj V y') _ _
      (Functor.hcongr_hom (congrArg (fun t => (t.app V).toFunctor) h₁) f)
      (Functor.hcongr_hom (congrArg (fun t => (t.app V).toFunctor) h₂) f)
  · intro V W v k
    have hcomp₁ : ∀ (t : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β),
        ((t ≫ₛ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β).naturality v).hom.toNatTrans.app k =
          ((t.naturality v).hom.toNatTrans.app k).fst := fun t =>
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app t
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) v k).trans (Category.comp_id _)
    have hcomp₂ : ∀ (t : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β),
        ((t ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).naturality v).hom.toNatTrans.app k =
          ((t.naturality v).hom.toNatTrans.app k).snd := fun t =>
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app t
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) v k).trans (Category.comp_id _)
    have hfst : HEq ((φ.naturality v).hom.toNatTrans.app k).fst
        ((ψ.naturality v).hom.toNatTrans.app k).fst :=
      (heq_of_eq (hcomp₁ φ)).symm.trans
        ((congr_arg_heq (fun t => (t.naturality v).hom.toNatTrans.app k) h₁).trans
          (heq_of_eq (hcomp₁ ψ)))
    have hsnd : HEq ((φ.naturality v).hom.toNatTrans.app k).snd
        ((ψ.naturality v).hom.toNatTrans.app k).snd :=
      (heq_of_eq (hcomp₂ φ)).symm.trans
        ((congr_arg_heq (fun t => (t.naturality v).hom.toNatTrans.app k) h₂).trans
          (heq_of_eq (hcomp₂ ψ)))
    have hx : (φ.app W).toFunctor.obj ((K.map v).toFunctor.obj k) =
        (ψ.app W).toFunctor.obj ((K.map v).toFunctor.obj k) :=
      hobj W ((K.map v).toFunctor.obj k)
    have hy : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).map v).toFunctor.obj
        ((φ.app V).toFunctor.obj k) =
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).map v).toFunctor.obj
          ((ψ.app V).toFunctor.obj k) :=
      congrArg (fun y => (((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).map v).toFunctor.obj y))
        (hobj V k)
    refine cp_hom_heq hx hy
      ((φ.naturality v).hom.toNatTrans.app k)
      ((ψ.naturality v).hom.toNatTrans.app k) ?_ ?_
    · exact hfst
    · exact hsnd

/-- The first projection of a lift into a 2-fiber product is its first factor. -/
theorem twoFiberProduct_lift_comp_fst_eq {F G H K : SchPseudofunctor.{u}}
    {α : F ⟶ H} {β : G ⟶ H} (a : K ⟶ F) (b : K ⟶ G)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := K) (G := H))
      (a ≫ₛ α) (b ≫ₛ β)) :
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e) ≫ₛ
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β = a := by
  apply cat_strongTrans_ext
  · intro V
    rfl
  · intro V W v x
    exact heq_of_eq
      ((Pseudofunctor.StrongTrans.comp_naturality_hom_app
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) v x).trans
        (Category.comp_id _))

/-- The second projection of a lift into a 2-fiber product is its second factor. -/
theorem twoFiberProduct_lift_comp_snd_eq {F G H K : SchPseudofunctor.{u}}
    {α : F ⟶ H} {β : G ⟶ H} (a : K ⟶ F) (b : K ⟶ G)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := K) (G := H))
      (a ≫ₛ α) (b ≫ₛ β)) :
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e) ≫ₛ
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β = b := by
  apply cat_strongTrans_ext
  · intro V
    rfl
  · intro V W v x
    exact heq_of_eq
      ((Pseudofunctor.StrongTrans.comp_naturality_hom_app
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β a b e)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) v x).trans
        (Category.comp_id _))

/-- Transparent abbreviation for the change-of-left-map comparison, used so that its
object and projection formulas hold definitionally. -/
noncomputable abbrev twoFiberProductChangeLeft {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p') :
    StackInGroupoids.Hom (HodgeAtoms.Stack.twoFibreProductStack p' q)
      (HodgeAtoms.Stack.twoFibreProductStack p q) :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p q
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' q)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' q)
    (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' q) ψ ≪≫
      TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p' q)

/-- The first projection of `twoFiberProductChangeLeft q ψ` is the first projection before. -/
theorem twoFiberProductChangeLeft_comp_fst {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p') :
    twoFiberProductChangeLeft q ψ ≫ₛ
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' q := by
  unfold twoFiberProductChangeLeft
  exact twoFiberProduct_lift_comp_fst_eq _ _ _

/-- The second projection of `twoFiberProductChangeLeft q ψ` is the second projection before. -/
theorem twoFiberProductChangeLeft_comp_snd {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p') :
    twoFiberProductChangeLeft q ψ ≫ₛ
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' q := by
  unfold twoFiberProductChangeLeft
  exact twoFiberProduct_lift_comp_snd_eq _ _ _

/-- The structure isomorphism of the image of an object under
`twoFiberProductChangeLeft q ψ`. -/
theorem twoFiberProductChangeLeft_app_obj_iso {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p')
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p' q).obj V) :
    HEq (((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj x).iso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).app x.fst ≪≫ x.iso) := by
  unfold twoFiberProductChangeLeft
  refine heq_of_eq ?_
  apply Iso.ext
  change (TauCeti.Stack.twoFiberProduct.liftIso p q
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' q)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' q)
    (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' q) ψ ≪≫
      TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p' q) V x).hom = _
  rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
  rw [Iso.trans_hom]
  simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  rw [CategoryTheory.Cat.Hom₂.comp_app]
  rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
  rw [Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  simp only [CategoryTheory.Cat.whiskerLeft_toNatTrans]
  rw [Functor.whiskerLeft_app]
  rw [Iso.trans_hom]
  change (ψ.hom.as.app V).toNatTrans.app
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' q).app V).toFunctor.obj x) ≫ x.iso.hom =
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).hom.app x.fst) ≫ x.iso.hom
  rw [CategoryTheory.Cat.Hom.toNatIso_hom]
  simp only [Pseudofunctor.StrongTrans.isoApp_hom]
  change (ψ.hom.as.app V).toNatTrans.app x.fst ≫ x.iso.hom = _
  rfl

/-- The first component of the image of an object under `twoFiberProductChangeLeft q ψ`
is unchanged. -/
theorem twoFiberProductChangeLeft_app_obj_fst {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p')
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p' q).obj V) :
    (((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj x).fst = x.fst := by
  unfold twoFiberProductChangeLeft
  rfl

/-- The second component of the image of an object under `twoFiberProductChangeLeft q ψ`
is unchanged. -/
theorem twoFiberProductChangeLeft_app_obj_snd {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p')
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p' q).obj V) :
    (((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj x).snd = x.snd := by
  unfold twoFiberProductChangeLeft
  rfl

/-- The object formula for the image of an object under `twoFiberProductChangeLeft q ψ`. -/
theorem twoFiberProductChangeLeft_app_obj {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p')
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p' q).obj V) :
    ((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj x =
      ⟨x.fst, x.snd,
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).app x.fst ≪≫ x.iso⟩ := by
  rcases x with ⟨xf, xs, xi⟩
  show ((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj ⟨xf, xs, xi⟩ =
      ⟨xf, xs, (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).app xf ≪≫ xi⟩
  cases hx : ((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj ⟨xf, xs, xi⟩ with
    | mk yf ys yi =>
      have hf : yf = xf := by
        have h := twoFiberProductChangeLeft_app_obj_fst q ψ V ⟨xf, xs, xi⟩
        rw [hx] at h
        exact h
      have hs : ys = xs := by
        have h := twoFiberProductChangeLeft_app_obj_snd q ψ V ⟨xf, xs, xi⟩
        rw [hx] at h
        exact h
      subst hf
      subst hs
      have hi : yi = (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).app yf ≪≫ xi := by
        have h := twoFiberProductChangeLeft_app_obj_iso q ψ V ⟨yf, ys, xi⟩
        rw [show ((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj ⟨yf, ys, xi⟩ =
            ⟨yf, ys, yi⟩ from hx] at h
        exact eq_of_heq h
      rw [hi]

/-- `twoFiberProductChangeLeft q ψ` and the change map for `ψ.symm` compose strictly to
the identity. -/
theorem twoFiberProductChangeLeft_comp_inv {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p') :
    twoFiberProductChangeLeft q ψ ≫ₛ twoFiberProductChangeLeft q ψ.symm =
      Pseudofunctor.StrongTrans.id
        (HodgeAtoms.Stack.twoFibreProductStack p' q).toSchPseudofunctor := by
  have cassoc : ∀ {A B D E : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
      (c : StackInGroupoids.Hom D E),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{u}) a b c
  apply twoFiberProduct_hom_ext
  · rw [cassoc, twoFiberProductChangeLeft_comp_fst q ψ.symm,
      twoFiberProductChangeLeft_comp_fst q ψ]
    exact (Category.id_comp (obj := StackInGroupoids.{u})
      (X := HodgeAtoms.Stack.twoFibreProductStack p' q) (Y := M)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' q)).symm
  · rw [cassoc, twoFiberProductChangeLeft_comp_snd q ψ.symm,
      twoFiberProductChangeLeft_comp_snd q ψ]
    exact (Category.id_comp (obj := StackInGroupoids.{u})
      (X := HodgeAtoms.Stack.twoFibreProductStack p' q) (Y := C)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' q)).symm
  · intro V k
    rcases k with ⟨kf, ks, ki⟩
    show HEq (((twoFiberProductChangeLeft q ψ.symm).app V).toFunctor.obj
        (((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj ⟨kf, ks, ki⟩)).iso.hom _
    have h1 := twoFiberProductChangeLeft_app_obj q ψ V ⟨kf, ks, ki⟩
    have h2 := twoFiberProductChangeLeft_app_obj q ψ.symm V
      (((twoFiberProductChangeLeft q ψ).app V).toFunctor.obj ⟨kf, ks, ki⟩)
    rw [h1] at h2
    dsimp only [] at h2
    have hBA : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ.symm V)).app kf =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).app kf).symm := by
      apply Iso.ext
      simp only [Iso.symm_hom, CategoryTheory.Iso.app_inv, CategoryTheory.Iso.app_hom,
        Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
    have h3 : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ.symm V)).app kf ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ V)).app kf ≪≫ ki = ki := by
      rw [← Iso.trans_assoc, hBA, Iso.symm_self_id, Iso.refl_trans]
    have hfid : ((Pseudofunctor.StrongTrans.id
          (HodgeAtoms.Stack.twoFibreProductStack p' q).toSchPseudofunctor).app
            V).toFunctor.obj ⟨kf, ks, ki⟩ = ⟨kf, ks, ki⟩ := rfl
    rw [h1]
    dsimp only []
    rw [h2, h3, hfid]
--

/-- `twoFiberProductChangeLeft q ψ.symm` and `twoFiberProductChangeLeft q ψ` compose strictly
to the identity. -/
theorem twoFiberProductChangeLeft_inv_comp {M B C : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom M B} (q : StackInGroupoids.Hom C B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p') :
    twoFiberProductChangeLeft q ψ.symm ≫ₛ twoFiberProductChangeLeft q ψ =
      Pseudofunctor.StrongTrans.id
        (HodgeAtoms.Stack.twoFibreProductStack p q).toSchPseudofunctor := by
  have h := twoFiberProductChangeLeft_comp_inv q ψ.symm
  rwa [Iso.symm_symm_eq] at h

/-- If a morphism `m` becomes equal to `n` after casting its source and target along
equalities of objects, then `m` and `n` are heterogeneously equal. -/
theorem twoFiberProduct_heq_of_eqToHom_comp {B : Type*} [Category B]
    {X X' Y Y' : B} (h1 : X = X') (h2 : Y' = Y) {m : X' ⟶ Y'} {n : X ⟶ Y}
    (hm : eqToHom h1 ≫ m ≫ eqToHom h2 = n) : HEq m n := by
  cases h1
  cases h2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  exact heq_of_eq hm

/-- Cancel a trailing `eqToHom` in a composite of morphisms: from `f ≫ eqToHom p = g`
conclude `f = g ≫ eqToHom p.symm`. -/
theorem twoFiberProduct_eqToHom_comp_cancel {B : Type*} [Category B]
    {X Y Z : B} {f : X ⟶ Y} {p : Y = Z} {g : X ⟶ Z}
    (h : f ≫ eqToHom p = g) : f = g ≫ eqToHom p.symm := by
  rw [← h, Category.assoc, eqToHom_trans,
    show p.trans p.symm = rfl from proof_irrel _ _, eqToHom_refl, Category.comp_id]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_presheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# A section of a representable separated morphism of stacks is a closed immersion

Let `q : P ⟶ X` be a morphism of Deligne–Mumford stacks representable by algebraic spaces with
separated projections (`IsRepresentableWith IsSeparatedHom q`), and let `s : X ⟶ P` be a section
(`s ≫ q ≅ 𝟙 X`). Then `s` is a closed immersion of stacks.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

local instance secStrongTransCategory {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    (F G : Pseudofunctor B C) :
    Category (Pseudofunctor.StrongTrans F G) :=
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)

set_option backward.isDefEq.respectTransparency false

/-- For an isomorphism `s ≫ q ≅ 𝟙 X` of strong transformations and an object `y` over `b`,
the component isomorphism `q_b (s_b y) ≅ y`. -/
noncomputable def secIsoAt {X P : StackInGroupoids.{u}}
    {s : StackInGroupoids.Hom X P} {q : StackInGroupoids.Hom P X}
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) (y : X.toSchPseudofunctor.obj ⟨b⟩) :
    (q.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj y) ≅ y :=
  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hsq ⟨b⟩)).app y

/-- The componentwise modification comparing `(x ≫ s) ≫ q` with `x = t ≫ q`, built from
the isomorphism `s ≫ q ≅ 𝟙 X`. -/
noncomputable def secModIso {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (s : StackInGroupoids.Hom X P)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :
    Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp t q) s) q ≅
      Pseudofunctor.StrongTrans.vcomp t q :=
  let x := Pseudofunctor.StrongTrans.vcomp t q
  let hwhisk : Pseudofunctor.StrongTrans.vcomp x
        (Pseudofunctor.StrongTrans.vcomp s q) ≅
      Pseudofunctor.StrongTrans.vcomp x
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :=
    { hom := Pseudofunctor.StrongTrans.whiskerLeft x hsq.hom
      inv := Pseudofunctor.StrongTrans.whiskerLeft x hsq.inv
      hom_inv_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro b
        have h := congrArg (fun m : Pseudofunctor.StrongTrans.Hom
            (Pseudofunctor.StrongTrans.vcomp s q)
            (Pseudofunctor.StrongTrans.vcomp s q) => m.as.app b) hsq.hom_inv_id
        change Bicategory.whiskerLeft (x.app b) (hsq.hom.as.app b) ≫
          Bicategory.whiskerLeft (x.app b) (hsq.inv.as.app b) = 𝟙 _
        rw [← Bicategory.whiskerLeft_comp]
        have h' : hsq.hom.as.app b ≫ hsq.inv.as.app b =
            𝟙 ((Pseudofunctor.StrongTrans.vcomp s q).app b) := h
        rw [h', Bicategory.whiskerLeft_id]
      inv_hom_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro b
        have h := congrArg (fun m : Pseudofunctor.StrongTrans.Hom
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) => m.as.app b)
          hsq.inv_hom_id
        change Bicategory.whiskerLeft (x.app b) (hsq.inv.as.app b) ≫
          Bicategory.whiskerLeft (x.app b) (hsq.hom.as.app b) = 𝟙 _
        rw [← Bicategory.whiskerLeft_comp]
        have h' : hsq.inv.as.app b ≫ hsq.hom.as.app b =
            𝟙 ((Pseudofunctor.StrongTrans.id X.toSchPseudofunctor).app b) := h
        rw [h', Bicategory.whiskerLeft_id] }
  Pseudofunctor.StrongTrans.associator x s q ≪≫ hwhisk ≪≫
    Pseudofunctor.StrongTrans.rightUnitor x

/-- The modification `(x ≫ s) ≫ q ⟶ x` attached to `s ≫ q ≅ 𝟙 X`. -/
noncomputable def secMod {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (s : StackInGroupoids.Hom X P)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :
    Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp t q) s) q)
      (Pseudofunctor.StrongTrans.vcomp t q) :=
  (secModIso t q s hsq).hom.as

/-- The component of `secMod` at `b` and `z` is the component of `secIsoAt` at `x_b z`. -/
theorem secMod_app_apply {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (s : StackInGroupoids.Hom X P)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (z : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
    ((secMod t q s hsq).app ⟨b⟩).toNatTrans.app z =
      (secIsoAt (X := X) (s := s) (q := q) hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj z)).hom := by
  dsimp only [secMod, secModIso, Pseudofunctor.StrongTrans.associator,
    Pseudofunctor.StrongTrans.rightUnitor, Pseudofunctor.StrongTrans.whiskerLeft]
  change (Bicategory.associator
        ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩) (s.app ⟨b⟩) (q.app ⟨b⟩)).hom.toNatTrans.app z ≫
      (Bicategory.whiskerLeft ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩)
        (hsq.hom.as.app ⟨b⟩)).toNatTrans.app z ≫
      (Bicategory.rightUnitor ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩)).hom.toNatTrans.app z =
    (secIsoAt (X := X) (s := s) (q := q) hsq b
      (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj z)).hom
  rw [CategoryTheory.Cat.associator_hom_app,
    CategoryTheory.Cat.whiskerLeft_app,
    CategoryTheory.Cat.rightUnitor_hom_app]
  dsimp only [secIsoAt, CategoryTheory.Pseudofunctor.StrongTrans.isoApp_hom,
    CategoryTheory.Cat.Hom.toNatIso_hom, CategoryTheory.Iso.app_hom]
  rw [CategoryTheory.Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  simp only [CategoryTheory.Cat.Hom.comp_toFunctor,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Cat.id_eq_id,
    CategoryTheory.Functor.id_obj, CategoryTheory.eqToHom_refl,
    Category.id_comp]
  erw [Category.comp_id]

/-- The identity modification has isomorphic components. -/
theorem modification_id_app_isIso {F G : SchPseudofunctor.{u}}
    {η : F.StrongTrans G} (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsIso ((Pseudofunctor.StrongTrans.Modification.id η).app b) := by
  rw [Pseudofunctor.StrongTrans.Modification.id_app]
  infer_instance

/-- The modification `secMod` has isomorphic components. -/
theorem secMod_app_isIso {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (s : StackInGroupoids.Hom X P)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsIso ((secMod t q s hsq).app b) := by
  refine ⟨⟨(secModIso t q s hsq).inv.as.app b, ?_, ?_⟩⟩
  · have h := congrArg (fun m : Pseudofunctor.StrongTrans.Hom
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp t q) s) q)
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp t q) s) q) => m.as.app b)
      (secModIso t q s hsq).hom_inv_id
    change (secModIso t q s hsq).hom.as.app b ≫
      (secModIso t q s hsq).inv.as.app b = 𝟙 _ at h ⊢
    exact h
  · have h := congrArg (fun m : Pseudofunctor.StrongTrans.Hom
        (Pseudofunctor.StrongTrans.vcomp t q)
        (Pseudofunctor.StrongTrans.vcomp t q) => m.as.app b)
      (secModIso t q s hsq).inv_hom_id
    change (secModIso t q s hsq).inv.as.app b ≫
      (secModIso t q s hsq).hom.as.app b = 𝟙 _ at h ⊢
    exact h

/-- The first canonical section of `R.toBase : R.space ⟶ h_T`, corresponding to the test point
`t : h_T ⟶ P`. -/
noncomputable def secSectionOne {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q)) :
    yoneda.obj T ⟶ R.space where
  app b := TypeCat.ofHom fun g =>
    secLiftPt q t R t
      (Pseudofunctor.StrongTrans.Modification.id
        (Pseudofunctor.StrongTrans.vcomp t q))
      (fun a => modification_id_app_isIso a) b g
  naturality {b b'} w := by
    ext g
    exact secLiftPt_natural q t R t
      (Pseudofunctor.StrongTrans.Modification.id
        (Pseudofunctor.StrongTrans.vcomp t q))
      (fun a => modification_id_app_isIso a) b b' w g

/-- The first canonical section is a section of `R.toBase`. -/
theorem secSectionOne_toBase {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q)) :
    secSectionOne t q R ≫ R.toBase = 𝟙 (yoneda.obj T) := by
  ext b g
  simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    TypeCat.Fun.toFun_apply]
  dsimp only [secSectionOne]
  change R.toBase.app b (secLiftPt q t R t
    (Pseudofunctor.StrongTrans.Modification.id
      (Pseudofunctor.StrongTrans.vcomp t q))
    (fun a => modification_id_app_isIso a) b g) = g
  dsimp only [secLiftPt]
  change R.toBase.app b (R.pointOf
    (secLiftC q t t (Pseudofunctor.StrongTrans.Modification.id
      (Pseudofunctor.StrongTrans.vcomp t q))
      (fun a => modification_id_app_isIso a) b g)) = g
  rw [SpaceRep.toBase_pointOf]
  change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b (secTg T b g)) = g
  rfl

/-- The second canonical section of `R.toBase : R.space ⟶ h_T`, corresponding to
`t' = (t ≫ q) ≫ s` and the modification coming from `s ≫ q ≅ 𝟙 X`. -/
noncomputable def secSectionTwo {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q)) :
    yoneda.obj T ⟶ R.space where
  app b := TypeCat.ofHom fun g =>
    secLiftPt q t R
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp t q) s)
      (secMod t q s hsq)
      (fun a => secMod_app_isIso t q s hsq a) b g
  naturality {b b'} w := by
    ext g
    exact secLiftPt_natural q t R
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp t q) s)
      (secMod t q s hsq)
      (fun a => secMod_app_isIso t q s hsq a) b b' w g

/-- The second canonical section is a section of `R.toBase`. -/
theorem secSectionTwo_toBase {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q)) :
    secSectionTwo s q hsq t R ≫ R.toBase = 𝟙 (yoneda.obj T) := by
  ext b g
  simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    TypeCat.Fun.toFun_apply]
  dsimp only [secSectionTwo]
  change R.toBase.app b (secLiftPt q t R
    (Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp t q) s)
    (secMod t q s hsq)
    (fun a => secMod_app_isIso t q s hsq a) b g) = g
  dsimp only [secLiftPt]
  change R.toBase.app b (R.pointOf
    (secLiftC q t
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp t q) s)
      (secMod t q s hsq)
      (fun a => secMod_app_isIso t q s hsq a) b g)) = g
  rw [SpaceRep.toBase_pointOf]
  change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b (secTg T b g)) = g
  rfl

/-- Naturality of the component isomorphism `secIsoAt` in the object `y`. -/
theorem secIsoAt_naturality {X P : StackInGroupoids.{u}}
    {s : StackInGroupoids.Hom X P} {q : StackInGroupoids.Hom P X}
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) {y y' : X.toSchPseudofunctor.obj ⟨b⟩} (f : y ⟶ y') :
    (q.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map f) ≫
        (secIsoAt hsq b y').hom =
      (secIsoAt hsq b y).hom ≫ f := by
  exact (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp hsq ⟨b⟩)).hom.naturality f

/-- The component formula of the first canonical section. -/
theorem secSectionOne_apply {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b) :
    (secSectionOne t q R).app b g =
      R.pointOf (secLiftC q t t
        (Pseudofunctor.StrongTrans.Modification.id
          (Pseudofunctor.StrongTrans.vcomp t q))
        (fun a => modification_id_app_isIso a) b g) := by
  dsimp only [secSectionOne]
  rfl

/-- The component formula of the second canonical section. -/
theorem secSectionTwo_apply {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b) :
    (secSectionTwo s q hsq t R).app b g =
      R.pointOf (secLiftC q t
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp t q) s)
        (secMod t q s hsq)
        (fun a => secMod_app_isIso t q s hsq a) b g) := by
  dsimp only [secSectionTwo]
  rfl

/-- The two canonical sections of `R.toBase` have the same projection to `h_T`. -/
theorem secSections_base_eq {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q)) :
    secSectionOne t q R ≫ R.toBase =
      secSectionTwo s q hsq t R ≫ R.toBase := by
  rw [secSectionOne_toBase, secSectionTwo_toBase]

/-- Two isomorphisms `s_b (x_b h) ≅ t_b h` whose `q`-images agree with the canonical
isomorphism `secIsoAt` are equal. -/
theorem secTheta_unique {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ)
    (h : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
    (θ₁ θ₂ :
      (s.app ⟨b⟩).toFunctor.obj
          (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj h) ≅
        (t.app ⟨b⟩).toFunctor.obj h)
    (h₁ : (q.app ⟨b⟩).toFunctor.map θ₁.hom =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj h)).hom)
    (h₂ : (q.app ⟨b⟩).toFunctor.map θ₂.hom =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj h)).hom) :
    θ₁ = θ₂ := by
  let xb : X.toSchPseudofunctor.obj ⟨b⟩ :=
    ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj h
  let c1 : CategoricalPullback (q.app ⟨b⟩).toFunctor
      ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor :=
    ⟨(s.app ⟨b⟩).toFunctor.obj xb, h, secIsoAt hsq b xb⟩
  let c2 : CategoricalPullback (q.app ⟨b⟩).toFunctor
      ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor :=
    ⟨(t.app ⟨b⟩).toFunctor.obj h, h, Iso.refl _⟩
  let m₁ : c1 ⟶ c2 := by
    refine ⟨θ₁.hom, 𝟙 h, ?_⟩
    change (q.app ⟨b⟩).toFunctor.map θ₁.hom ≫ 𝟙 _ =
      (secIsoAt hsq b xb).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.map (𝟙 h)
    rw [h₁, CategoryTheory.Functor.map_id]
    rfl
  let m₂ : c1 ⟶ c2 := by
    refine ⟨θ₂.hom, 𝟙 h, ?_⟩
    change (q.app ⟨b⟩).toFunctor.map θ₂.hom ≫ 𝟙 _ =
      (secIsoAt hsq b xb).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.map (𝟙 h)
    rw [h₂, CategoryTheory.Functor.map_id]
    rfl
  have hEq : m₁ = m₂ := (R.subsingleton_hom b c1 c2).elim _ _
  have hhom : θ₁.hom = θ₂.hom := by
    simpa [m₁, m₂] using congrArg (fun m : c1 ⟶ c2 => m.fst) hEq
  exact Iso.ext hhom

noncomputable abbrev secTS {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (s : StackInGroupoids.Hom X P) :
    Pseudofunctor.StrongTrans (schemeStack T).toSchPseudofunctor P.toSchPseudofunctor :=
  Pseudofunctor.StrongTrans.vcomp
    (Pseudofunctor.StrongTrans.vcomp t q) s

noncomputable abbrev secE1 {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) :
    Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp t q)
      (Pseudofunctor.StrongTrans.vcomp t q) :=
  Pseudofunctor.StrongTrans.Modification.id _

theorem secE1_iso {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsIso ((secE1 t q).app b) :=
  modification_id_app_isIso b

noncomputable abbrev secE2 {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (s : StackInGroupoids.Hom X P)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :
    Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp (secTS t q s) q)
      (Pseudofunctor.StrongTrans.vcomp t q) :=
  secMod t q s hsq

theorem secE2_iso {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X) (s : StackInGroupoids.Hom X P)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsIso ((secE2 t q s hsq).app b) :=
  secMod_app_isIso t q s hsq b

/-- The chosen isomorphism between the two lifted pullback objects over an element of the
equalizer. -/
noncomputable def secChoiceIso {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ)
    (x : (equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).obj b) :
    secLiftC q t t (secE1 t q) (secE1_iso t q) b
        ((equalizer.ι (secSectionOne t q R)
          (secSectionTwo s q hsq t R)).app b x) ≅
      secLiftC q t (secTS t q s) (secE2 t q s hsq)
        (secE2_iso t q s hsq) b
        ((equalizer.ι (secSectionOne t q R)
          (secSectionTwo s q hsq t R)).app b x) := by
  classical
  let u₁ := secSectionOne t q R
  let u₂ := secSectionTwo s q hsq t R
  let g := (equalizer.ι u₁ u₂).app b x
  have hEq0 : u₁.app b g = u₂.app b g := by
    have h := congrArg (fun m : equalizer u₁ u₂ ⟶ R.space => m.app b x)
      (equalizer.condition u₁ u₂)
    simpa [u₁, u₂, g] using h
  dsimp only [u₁, u₂] at hEq0
  rw [secSectionOne_apply, secSectionTwo_apply] at hEq0
  change R.pointOf (secLiftC q t t (secE1 t q) (secE1_iso t q) b g) =
    R.pointOf (secLiftC q t (secTS t q s) (secE2 t q s hsq)
      (secE2_iso t q s hsq) b g) at hEq0
  exact Classical.choice ((R.pointOf_eq_iff).1 hEq0)

/-- The object of `X ×_P h_T` attached to an element of the equalizer of the two sections. -/
noncomputable abbrev secEquivObj {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ)
    (x : (equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).obj b) :
    CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  let g := (equalizer.ι (secSectionOne t q R)
    (secSectionTwo s q hsq t R)).app b x
  let e := secChoiceIso s q hsq t R b x
  ⟨((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj (secTg T b g),
    secTg T b g, asIso e.inv.fst⟩

/-- The structure isomorphism of `secLiftC` for the identity modification is the identity. -/
theorem secLiftC_one_iso_hom {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (q : StackInGroupoids.Hom P X)
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b) :
    (secLiftC q t t (secE1 t q) (secE1_iso t q) b g).iso.hom = 𝟙 _ := by
  dsimp only [secLiftC, secE1, secE1_iso]
  change ((Pseudofunctor.StrongTrans.Modification.id
      (Pseudofunctor.StrongTrans.vcomp t q)).app ⟨b⟩).toNatTrans.app
        (secTg T b g) = 𝟙 _
  rw [Pseudofunctor.StrongTrans.Modification.id_app]
  exact CategoryTheory.Cat.Hom₂.id_app _ _

/-- The structure isomorphism of `secLiftC` for `secE2` is the canonical component
isomorphism `secIsoAt`. -/
theorem secLiftC_two_iso_hom {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b) :
    (secLiftC q t (secTS t q s) (secE2 t q s hsq)
      (secE2_iso t q s hsq) b g).iso.hom =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          (secTg T b g))).hom := by
  dsimp only [secLiftC, secE2, secE2_iso, secTS]
  change ((secMod t q s hsq).app ⟨b⟩).toNatTrans.app (secTg T b g) = _
  exact secMod_app_apply t q s hsq b (secTg T b g)

/-- For an isomorphism `e` between the two lifted pullback objects, the inverse of its first
leg has `q`-image equal to the canonical `secIsoAt` isomorphism. -/
theorem secIso_inv_fst_map {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b)
    (e : secLiftC q t t (secE1 t q) (secE1_iso t q) b g ≅
      secLiftC q t (secTS t q s) (secE2 t q s hsq)
        (secE2_iso t q s hsq) b g) :
    (q.app ⟨b⟩).toFunctor.map e.inv.fst =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          (secTg T b g))).hom := by
  let c1 := secLiftC q t t (secE1 t q) (secE1_iso t q) b g
  let c2 := secLiftC q t (secTS t q s) (secE2 t q s hsq)
    (secE2_iso t q s hsq) b g
  let Hmap : (q.app ⟨b⟩).toFunctor.obj c1.fst ≅
      (q.app ⟨b⟩).toFunctor.obj c2.fst :=
    (q.app ⟨b⟩).toFunctor.mapIso (asIso e.hom.fst)
  have hc1 : c1.iso.hom = 𝟙 _ := by
    change (secLiftC q t t (secE1 t q) (secE1_iso t q) b g).iso.hom = 𝟙 _
    exact secLiftC_one_iso_hom t q b g
  have hc2 : c2.iso.hom =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          (secTg T b g))).hom := by
    change (secLiftC q t (secTS t q s) (secE2 t q s hsq)
      (secE2_iso t q s hsq) b g).iso.hom = _
    exact secLiftC_two_iso_hom s q hsq t b g
  have hsnd : e.hom.snd = 𝟙 (secTg T b g) :=
    hom_schemeFibre_eq e.hom.snd _
  have hw := e.hom.w
  change (q.app ⟨b⟩).toFunctor.map e.hom.fst ≫ c2.iso.hom =
    c1.iso.hom ≫ ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.map
      e.hom.snd at hw
  rw [hc1, hc2, hsnd, CategoryTheory.Functor.map_id] at hw
  have hM : Hmap.hom ≫
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          (secTg T b g))).hom = 𝟙 _ := by
    simpa [Hmap] using hw
  have hcomp := congrArg CategoricalPullback.Hom.fst e.inv_hom_id
  change e.inv.fst ≫ e.hom.fst = 𝟙 c2.fst at hcomp
  have hcomp' := congrArg (q.app ⟨b⟩).toFunctor.map hcomp
  rw [CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id] at hcomp'
  have hinv2 : (q.app ⟨b⟩).toFunctor.map e.inv.fst ≫ Hmap.hom = 𝟙 _ := by
    simpa [Hmap] using hcomp'
  have h1 := CategoryTheory.IsIso.inv_eq_of_inv_hom_id hinv2
  have h2 := CategoryTheory.IsIso.inv_eq_of_hom_inv_id hM
  exact h1.symm.trans h2

/-- The structure isomorphism of `secEquivObj` has `q`-image equal to `secIsoAt`. -/
theorem secEquivObj_iso_map {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ)
    (x : (equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).obj b) :
    (q.app ⟨b⟩).toFunctor.map (secEquivObj s q hsq t R b x).iso.hom =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          (secTg T b ((equalizer.ι (secSectionOne t q R)
            (secSectionTwo s q hsq t R)).app b x)))).hom := by
  dsimp only [secEquivObj]
  exact secIso_inv_fst_map s q hsq t b _ (secChoiceIso s q hsq t R b x)

/-- The fibre of `CategoricalPullback s_b t_b` is thin, since `s` is a section of `q`. -/
theorem secSectionThin {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (c d : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Subsingleton (c ⟶ d) := by
  haveI : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) := by
    dsimp only [schemeStack]
    infer_instance
  have hη : (s.app ⟨b⟩).toFunctor ⋙ (q.app ⟨b⟩).toFunctor ≅ 𝟭 _
      := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hsq ⟨b⟩)
  exact subsingleton_hom_categoricalPullback_section (q.app ⟨b⟩).toFunctor
    (s.app ⟨b⟩).toFunctor hη (t.app ⟨b⟩).toFunctor c d

/-- The canonical isomorphism `s_b(x_b h) ≅ t_b h` attached to an object of
`CategoricalPullback s_b t_b`. -/
noncomputable def secThetaOfObj {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (s.app ⟨b⟩).toFunctor.obj
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj c.snd) ≅
      (t.app ⟨b⟩).toFunctor.obj c.snd :=
  let β : c.fst ≅
      ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj c.snd :=
    (secIsoAt hsq b c.fst).symm ≪≫
      (q.app ⟨b⟩).toFunctor.mapIso c.iso
  ((s.app ⟨b⟩).toFunctor.mapIso β).symm ≪≫ c.iso

/-- The `q`-image of `secThetaOfObj` is the canonical component `secIsoAt`. -/
theorem secThetaOfObj_map {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (q.app ⟨b⟩).toFunctor.map (secThetaOfObj s q hsq t b c).hom =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          c.snd)).hom := by
  let xb : X.toSchPseudofunctor.obj ⟨b⟩ :=
    ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj c.snd
  let Hc := secIsoAt hsq b c.fst
  let Hx := secIsoAt hsq b xb
  let C : (q.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj c.fst) ≅
      xb :=
    (q.app ⟨b⟩).toFunctor.mapIso c.iso
  let β : c.fst ≅ xb := Hc.symm ≪≫ C
  let Sβ : (s.app ⟨b⟩).toFunctor.obj c.fst ≅
      (s.app ⟨b⟩).toFunctor.obj xb :=
    (s.app ⟨b⟩).toFunctor.mapIso β
  let A : (q.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj c.fst) ≅
      (q.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj xb) :=
    (q.app ⟨b⟩).toFunctor.mapIso Sβ
  have hnat : A ≪≫ Hx = Hc ≪≫ β := by
    apply Iso.ext
    change (q.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map β.hom) ≫
      Hx.hom = Hc.hom ≫ β.hom
    exact secIsoAt_naturality hsq b β.hom
  have hβeq : Hc ≪≫ β = C := by
    simpa only [β] using Iso.self_symm_id_assoc Hc C
  have hIso : A.symm ≪≫ C = Hx := by
    rw [← hnat.trans hβeq, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  have hθ : secThetaOfObj s q hsq t b c = Sβ.symm ≪≫ c.iso := by
    dsimp only [secThetaOfObj, Sβ]
  have hθmap : (q.app ⟨b⟩).toFunctor.mapIso (secThetaOfObj s q hsq t b c) =
      A.symm ≪≫ C := by
    rw [hθ]
    dsimp only [A, Sβ, C]
    rw [Functor.mapIso_trans, Functor.mapIso_symm]
  exact congrArg Iso.hom (hθmap.trans hIso)

/-- The Yoneda equivalence sends precomposition with a morphism of schemes to evaluation. -/
theorem secYonedaMap_comp_app {T : Scheme.{u}} {F : SchemePresheaf.{u}}
    (u : yoneda.obj T ⟶ F) {b : Scheme.{u}ᵒᵖ} (g : (yoneda.obj T).obj b) :
    yonedaEquiv (X := b.unop) (F := F) (yoneda.map g ≫ u) = u.app b g := by
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]

/-- An element of the equalizer presheaf over `b` from a point `g` satisfying the equalizer
condition at `b`. -/
noncomputable def secEqElem {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b)
    (h : (secSectionOne t q R).app b g =
      (secSectionTwo s q hsq t R).app b g) :
    (equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).obj b :=
  yonedaEquiv (X := b.unop) (F := equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R))
    (equalizer.lift (yoneda.map g) (by
      apply yonedaEquiv.injective
      rw [secYonedaMap_comp_app, secYonedaMap_comp_app]
      exact h))

/-- The equalizer inclusion sends `secEqElem` to `g`. -/
theorem secEqElem_ι {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b)
    (h : (secSectionOne t q R).app b g =
      (secSectionTwo s q hsq t R).app b g) :
    (equalizer.ι (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).app b (secEqElem s q hsq t R b g h) = g := by
  let hNat : yoneda.map g ≫ secSectionOne t q R =
      yoneda.map g ≫ secSectionTwo s q hsq t R := by
    apply yonedaEquiv.injective
    rw [secYonedaMap_comp_app, secYonedaMap_comp_app]
    exact h
  let lift := equalizer.lift (yoneda.map g) hNat
  have hcomp : yonedaEquiv (X := b.unop) (F := yoneda.obj T)
      (lift ≫ equalizer.ι (secSectionOne t q R)
        (secSectionTwo s q hsq t R)) = g := by
    rw [equalizer.lift_ι, yonedaEquiv_yoneda_map]
  have hval : yonedaEquiv (X := b.unop) (F := equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)) lift =
      secEqElem s q hsq t R b g h := rfl
  rw [yonedaEquiv_comp] at hcomp
  rw [hval] at hcomp
  exact hcomp

/-- The equivalence between objects of a scheme stack fibre and morphisms into the scheme sends
`secTg` to the underlying morphism. -/
theorem secTg_objEquiv {T : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    (h : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
    secTg T b (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b h) = h := by
  cases h with
  | up hd => cases hd; rfl

/-- The inverse of `secThetaOfObj` maps under `q` to the inverse of `secIsoAt`. -/
theorem secThetaOfObj_inv_map {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (q.app ⟨b⟩).toFunctor.map (secThetaOfObj s q hsq t b c).inv =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          c.snd)).inv := by
  have hIso : (q.app ⟨b⟩).toFunctor.mapIso (secThetaOfObj s q hsq t b c) =
      secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj c.snd) :=
    Iso.ext (secThetaOfObj_map s q hsq t b c)
  exact congrArg Iso.inv hIso

/-- The equalizer element attached to an object of `X ×_P h_T` over `b`. -/
noncomputable def secObjEqualizer {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).obj b := by
  classical
  rcases c with ⟨a, h, α⟩
  rcases h with ⟨⟨g⟩⟩
  let c0 : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    ⟨a, secTg T b g, α⟩
  have hEq : (secSectionOne t q R).app b g =
      (secSectionTwo s q hsq t R).app b g := by
    let c1 := secLiftC q t t (secE1 t q) (secE1_iso t q) b g
    let c2 := secLiftC q t (secTS t q s) (secE2 t q s hsq)
      (secE2_iso t q s hsq) b g
    let X : X.toSchPseudofunctor.obj ⟨b⟩ :=
      ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj (secTg T b g)
    let θ := secThetaOfObj s q hsq t b c0
    have hc1 : c1.iso.hom = 𝟙 ((q.app ⟨b⟩).toFunctor.obj c1.fst) :=
      secLiftC_one_iso_hom t q b g
    have hc2 : c2.iso.hom =
        (secIsoAt hsq b X).hom := secLiftC_two_iso_hom s q hsq t b g
    have hθinv : (q.app ⟨b⟩).toFunctor.map θ.inv = (secIsoAt hsq b X).inv :=
      secThetaOfObj_inv_map s q hsq t b c0
    let eIso : c1 ≅ c2 :=
      CategoricalPullback.mkIso θ.symm (Iso.refl (secTg T b g)) (by
        change (q.app ⟨b⟩).toFunctor.map θ.inv ≫ c2.iso.hom =
          c1.iso.hom ≫ ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.map
            (𝟙 (secTg T b g))
        rw [hθinv, hc2, hc1, CategoryTheory.Functor.map_id, Category.comp_id]
        exact Iso.inv_hom_id (secIsoAt hsq b X))
    have hpt : R.pointOf c1 = R.pointOf c2 :=
      (R.pointOf_eq_iff).mpr ⟨eIso⟩
    rw [secSectionOne_apply, secSectionTwo_apply]
    change R.pointOf (secLiftC q t t (secE1 t q) (secE1_iso t q) b g) =
      R.pointOf (secLiftC q t (secTS t q s) (secE2 t q s hsq)
        (secE2_iso t q s hsq) b g)
    exact hpt
  exact secEqElem s q hsq t R b g hEq

/-- Every object of `X ×_P h_T` over `b` is isomorphic to `secEquivObj` of some element of the
equalizer. -/
theorem secObj_essSurj {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    ∃ x : (equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).obj b,
      Nonempty (secEquivObj s q hsq t R b x ≅ c) := by
  classical
  rcases c with ⟨a, h, α⟩
  rcases h with ⟨⟨g⟩⟩
  let c0 : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    ⟨a, secTg T b g, α⟩
  let x0 := secObjEqualizer s q hsq t R b c0
  let g0 := (equalizer.ι (secSectionOne t q R)
    (secSectionTwo s q hsq t R)).app b x0
  have hg0 : g0 = g := by
    dsimp only [g0, x0, secObjEqualizer]
    exact secEqElem_ι s q hsq t R b g _
  let E0 : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := secTg T b g0
  have hE0 : E0 = secTg T b g := congrArg (secTg T b) hg0
  let e_r : E0 ≅ secTg T b g := eqToIso hE0
  let α' : (s.app ⟨b⟩).toFunctor.obj a ≅ (t.app ⟨b⟩).toFunctor.obj E0 :=
    α ≪≫ (t.app ⟨b⟩).toFunctor.mapIso e_r.symm
  let c' : CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    ⟨a, E0, α'⟩
  let X0 : X.toSchPseudofunctor.obj ⟨b⟩ :=
    ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj E0
  let β' : a ≅ X0 :=
    (secIsoAt hsq b a).symm ≪≫ (q.app ⟨b⟩).toFunctor.mapIso α'
  let θ' := secThetaOfObj s q hsq t b c'
  let e := secChoiceIso s q hsq t R b x0
  let d1 := secEquivObj s q hsq t R b x0
  have hθmap : (q.app ⟨b⟩).toFunctor.map θ'.hom =
      (secIsoAt hsq b X0).hom :=
    secThetaOfObj_map s q hsq t b c'
  have hdmap : (q.app ⟨b⟩).toFunctor.map (asIso e.inv.fst).hom =
      (secIsoAt hsq b X0).hom := by
    change (q.app ⟨b⟩).toFunctor.map e.inv.fst =
      (secIsoAt hsq b
        (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj
          (secTg T b g0))).hom
    exact secIso_inv_fst_map s q hsq t b g0 e
  have hθ_eq : θ' = asIso e.inv.fst :=
    secTheta_unique s q hsq t R b E0 θ' (asIso e.inv.fst) hθmap hdmap
  have hmain : (s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α'.hom =
      (asIso e.inv.fst).hom := by
    have hθhom : θ'.hom =
        (s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α'.hom := by
      dsimp only [θ', secThetaOfObj, β']
      simp only [Iso.trans_hom, Iso.symm_hom,
        CategoryTheory.Functor.mapIso_inv]
      rfl
    rw [← hθhom, hθ_eq]
  have hd1iso : d1.iso.hom = (asIso e.inv.fst).hom := by
    dsimp only [d1, secEquivObj]
  refine ⟨x0, ⟨CategoricalPullback.mkIso β'.symm e_r ?_⟩⟩
  change (s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α.hom =
    d1.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map e_r.hom
  have hcomp_inv : (t.app ⟨b⟩).toFunctor.map e_r.symm.hom ≫
      (t.app ⟨b⟩).toFunctor.map e_r.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.symm_hom, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have hα' : α'.hom = α.hom ≫ (t.app ⟨b⟩).toFunctor.map e_r.symm.hom := rfl
  have h1 : ((s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α.hom) ≫
      (t.app ⟨b⟩).toFunctor.map e_r.symm.hom = d1.iso.hom := by
    rw [Category.assoc, ← hα']
    rw [← hd1iso]
    exact hmain
  calc (s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α.hom
      = ((s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α.hom) ≫ 𝟙 _ := by
          rw [Category.comp_id]
    _ = ((s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α.hom) ≫
          ((t.app ⟨b⟩).toFunctor.map e_r.symm.hom ≫
            (t.app ⟨b⟩).toFunctor.map e_r.hom) := by rw [hcomp_inv]
    _ = (((s.app ⟨b⟩).toFunctor.map (β'.symm).hom ≫ α.hom) ≫
          (t.app ⟨b⟩).toFunctor.map e_r.symm.hom) ≫
            (t.app ⟨b⟩).toFunctor.map e_r.hom :=
              (Category.assoc _ _ _).symm
    _ = d1.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map e_r.hom := by rw [h1]



/-- Generalized uniqueness: isomorphisms `s_b(a) ≅ t_b(h)` whose `q`-images are prescribed by
`secIsoAt` and an arbitrary isomorphism `a ≅ (t ≫ q)_b h` are unique. -/
theorem secTheta_unique_gen {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ)
    (a : X.toSchPseudofunctor.obj ⟨b⟩)
    (h : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
    (η : a ≅ ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj h)
    (θ₁ θ₂ : (s.app ⟨b⟩).toFunctor.obj a ≅ (t.app ⟨b⟩).toFunctor.obj h)
    (h₁ : (q.app ⟨b⟩).toFunctor.map θ₁.hom =
      (secIsoAt hsq b a).hom ≫ η.hom)
    (h₂ : (q.app ⟨b⟩).toFunctor.map θ₂.hom =
      (secIsoAt hsq b a).hom ≫ η.hom) :
    θ₁ = θ₂ := by
  let c1 : CategoricalPullback (q.app ⟨b⟩).toFunctor
      ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor :=
    ⟨(s.app ⟨b⟩).toFunctor.obj a, h, secIsoAt hsq b a ≪≫ η⟩
  let c2 : CategoricalPullback (q.app ⟨b⟩).toFunctor
      ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor :=
    ⟨(t.app ⟨b⟩).toFunctor.obj h, h,
      Iso.refl (((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.obj h)⟩
  let m₁ : c1 ⟶ c2 := by
    refine ⟨θ₁.hom, 𝟙 h, ?_⟩
    change (q.app ⟨b⟩).toFunctor.map θ₁.hom ≫ 𝟙 _ =
      (secIsoAt hsq b a ≪≫ η).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.map (𝟙 h)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id,
      Iso.trans_hom]
    exact h₁
  let m₂ : c1 ⟶ c2 := by
    refine ⟨θ₂.hom, 𝟙 h, ?_⟩
    change (q.app ⟨b⟩).toFunctor.map θ₂.hom ≫ 𝟙 _ =
      (secIsoAt hsq b a ≪≫ η).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor.map (𝟙 h)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id,
      Iso.trans_hom]
    exact h₂
  have hEq : m₁ = m₂ := (R.subsingleton_hom b c1 c2).elim _ _
  have hhom : θ₁.hom = θ₂.hom := by
    simpa [m₁, m₂] using congrArg (fun m : c1 ⟶ c2 => m.fst) hEq
  exact Iso.ext hhom

/-- Base-change compatibility of the canonical component isomorphism `secIsoAt`. -/
theorem secIsoAt_base_change {X P : StackInGroupoids.{u}}
    {s : StackInGroupoids.Hom X P} {q : StackInGroupoids.Hom P X}
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : X.toSchPseudofunctor.obj ⟨b⟩) :
    (q.app ⟨b'⟩).toFunctor.map
        ((s.naturality u.toLoc).hom.toNatTrans.app x) ≫
      (q.naturality u.toLoc).hom.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x) ≫
      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
        ((secIsoAt hsq b x).hom) =
      (secIsoAt hsq b'
        ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj x)).hom := by
  have hmod := modification_naturality_app (e := hsq.hom.as) (f := u.toLoc) (x := x)
  have hnat_id : ((Pseudofunctor.StrongTrans.id X.toSchPseudofunctor).naturality u.toLoc).hom.toNatTrans.app x = 𝟙 _ := by
    change ((𝟙 X.toSchPseudofunctor : X.toSchPseudofunctor ⟶
      X.toSchPseudofunctor).naturality u.toLoc).hom.toNatTrans.app x = 𝟙 _
    exact Pseudofunctor.StrongTrans.id_naturality_hom_app u.toLoc x
  rw [hnat_id] at hmod
  dsimp only [Pseudofunctor.StrongTrans.id] at hmod
  simp only [CategoryTheory.Cat.Hom.comp_toFunctor,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Cat.Hom.id_toFunctor,
    CategoryTheory.Functor.id_obj] at hmod
  simp only [Category.comp_id] at hmod
  have hcomp : ((Pseudofunctor.StrongTrans.vcomp s q).naturality u.toLoc).hom.toNatTrans.app x =
      (q.app ⟨b'⟩).toFunctor.map
          ((s.naturality u.toLoc).hom.toNatTrans.app x) ≫
        (q.naturality u.toLoc).hom.toNatTrans.app
          ((s.app ⟨b⟩).toFunctor.obj x) := by
    exact Pseudofunctor.StrongTrans.comp_naturality_hom_app s q u.toLoc x
  have hb : (hsq.hom.as.app ⟨b'⟩).toNatTrans.app
        ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj x) =
      (secIsoAt hsq b'
        ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj x)).hom := by
    dsimp only [secIsoAt]
    rw [CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
  have hb0 : (hsq.hom.as.app ⟨b⟩).toNatTrans.app x =
      (secIsoAt hsq b x).hom := by
    dsimp only [secIsoAt]
    rw [CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
  rw [hb, hb0] at hmod
  rw [hcomp] at hmod
  rw [Category.assoc] at hmod
  exact hmod.symm

/-- The component isomorphism for naturality of the comparison functor along `u : b ⟶ b'`. -/
noncomputable def secEquivNatComponent {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (x : (equalizer (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).obj b) :
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} s t u).obj
        (secEquivObj s q hsq t R b x) ≅
      secEquivObj s q hsq t R b'
        ((equalizer (secSectionOne t q R)
          (secSectionTwo s q hsq t R)).map u x) := by
  classical
  let E := equalizer (secSectionOne t q R) (secSectionTwo s q hsq t R)
  let g : (yoneda.obj T).obj b := (equalizer.ι (secSectionOne t q R)
    (secSectionTwo s q hsq t R)).app b x
  let g' : (yoneda.obj T).obj b' := (equalizer.ι (secSectionOne t q R)
    (secSectionTwo s q hsq t R)).app b' (E.map u x)
  have hg : g' = u.unop ≫ g := by
    have h := NatTrans.naturality_apply (F := E) (G := yoneda.obj T)
      (equalizer.ι (secSectionOne t q R)
        (secSectionTwo s q hsq t R)) u x
    simpa [g, g', E] using h
  let A0 := secEquivObj s q hsq t R b x
  let A1 := secEquivObj s q hsq t R b' (E.map u x)
  let Am := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} s t u).obj A0
  have hEqSnd : A1.snd = Am.snd := by
    dsimp only [A1, Am, A0, secEquivObj, g', g, E]
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd]
    rw [schemeStack_map_secTg]
    rw [show (equalizer.ι (secSectionOne t q R)
        (secSectionTwo s q hsq t R)).app b'
          ((equalizer (secSectionOne t q R)
            (secSectionTwo s q hsq t R)).map u x) =
        u.unop ≫ (equalizer.ι (secSectionOne t q R)
          (secSectionTwo s q hsq t R)).app b x from hg]
  let e0 : ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b'⟩).toFunctor.obj
        (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj A0.snd) ≅
      (X.toSchPseudofunctor.map u.toLoc).toFunctor.obj A0.fst :=
    (CategoryTheory.Cat.Hom.toNatIso
      ((Pseudofunctor.StrongTrans.vcomp t q).naturality u.toLoc)).app A0.snd
  have hX : A1.fst = ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b'⟩).toFunctor.obj Am.snd := by
    simpa only [A1, Am, secEquivObj] using
      congrArg (fun z => ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b'⟩).toFunctor.obj z)
        hEqSnd
  let e_l : Am.fst ≅ A1.fst := e0.symm ≪≫ (eqToIso hX).symm
  let e_r : Am.snd ≅ A1.snd := eqToIso hEqSnd.symm
  refine CategoricalPullback.mkIso e_l e_r ?_
  have hAm_iso : Am.iso.hom =
      (s.naturality u.toLoc).hom.toNatTrans.app A0.fst ≫
      (P.toSchPseudofunctor.map u.toLoc).toFunctor.map A0.iso.hom ≫
      (t.naturality u.toLoc).inv.toNatTrans.app A0.snd := by
    dsimp only [Am]
    rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
      TauCeti.Stack.twoFiberProduct.mapIso_hom]
  have hA0q : (q.app ⟨b⟩).toFunctor.map A0.iso.hom =
      (secIsoAt hsq b A0.fst).hom := by
    simpa only [A0, secEquivObj] using secEquivObj_iso_map s q hsq t R b x
  have hA1q : (q.app ⟨b'⟩).toFunctor.map A1.iso.hom =
      (secIsoAt hsq b' A1.fst).hom := by
    simpa only [A1, secEquivObj, E] using
      secEquivObj_iso_map s q hsq t R b' (E.map u x)
  let sx : P.toSchPseudofunctor.obj ⟨b⟩ := (s.app ⟨b⟩).toFunctor.obj A0.fst
  let tx : P.toSchPseudofunctor.obj ⟨b⟩ := (t.app ⟨b⟩).toFunctor.obj A0.snd
  let qNatIso := CategoryTheory.Cat.Hom.toNatIso (q.naturality u.toLoc)
  let qNat (z : P.toSchPseudofunctor.obj ⟨b⟩) := qNatIso.app z
  have hq_nat : (q.app ⟨b'⟩).toFunctor.map
        ((P.toSchPseudofunctor.map u.toLoc).toFunctor.map A0.iso.hom) ≫
        (qNat tx).hom =
      (qNat sx).hom ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
          ((q.app ⟨b⟩).toFunctor.map A0.iso.hom) := by
    have h := qNatIso.hom.naturality A0.iso.hom
    dsimp only [qNat, qNatIso, sx, tx] at h ⊢
    rw [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_hom]
    change (P.toSchPseudofunctor.map u.toLoc ≫ q.app ⟨b'⟩).toFunctor.map A0.iso.hom ≫
        qNatIso.hom.app ((t.app ⟨b⟩).toFunctor.obj A0.snd) =
      qNatIso.hom.app ((s.app ⟨b⟩).toFunctor.obj A0.fst) ≫
        (q.app ⟨b⟩ ≫ X.toSchPseudofunctor.map u.toLoc).toFunctor.map A0.iso.hom
    exact h
  have he0_hom : e0.hom =
      ((Pseudofunctor.StrongTrans.vcomp t q).naturality u.toLoc).hom.toNatTrans.app A0.snd := by
    dsimp only [e0]
    rw [CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom]
  have hcomp_e0 : e0.hom =
      (q.app ⟨b'⟩).toFunctor.map
          ((t.naturality u.toLoc).hom.toNatTrans.app A0.snd) ≫
        (qNat tx).hom := by
    rw [he0_hom]
    have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app t q u.toLoc A0.snd
    rw [show ((Pseudofunctor.StrongTrans.vcomp t q).naturality u.toLoc).hom.toNatTrans.app A0.snd =
      (q.app ⟨b'⟩).toFunctor.map
          ((t.naturality u.toLoc).hom.toNatTrans.app A0.snd) ≫
        (q.naturality u.toLoc).hom.toNatTrans.app
          ((t.app ⟨b⟩).toFunctor.obj A0.snd) from hcomp]
    congr 1
  have ht_rel : (q.app ⟨b'⟩).toFunctor.map
        ((t.naturality u.toLoc).inv.toNatTrans.app A0.snd) =
      (qNat tx).hom ≫ e0.inv := by
    let A := (q.app ⟨b'⟩).toFunctor.map
      ((t.naturality u.toLoc).hom.toNatTrans.app A0.snd)
    let B := (q.app ⟨b'⟩).toFunctor.map
      ((t.naturality u.toLoc).inv.toNatTrans.app A0.snd)
    let C := (qNat tx).hom ≫ e0.inv
    have hAB : A ≫ B = 𝟙 _ := by
      dsimp only [A, B]
      have h := CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app
        (t.naturality u.toLoc) A0.snd
      calc (q.app ⟨b'⟩).toFunctor.map
              ((t.naturality u.toLoc).hom.toNatTrans.app A0.snd) ≫
            (q.app ⟨b'⟩).toFunctor.map
              ((t.naturality u.toLoc).inv.toNatTrans.app A0.snd)
          = (q.app ⟨b'⟩).toFunctor.map
              (((t.naturality u.toLoc).hom.toNatTrans.app A0.snd) ≫
                ((t.naturality u.toLoc).inv.toNatTrans.app A0.snd)) :=
              (CategoryTheory.Functor.map_comp _ _ _).symm
        _ = (q.app ⟨b'⟩).toFunctor.map (𝟙 _) := by rw [h]
        _ = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    have hBA : B ≫ A = 𝟙 _ := by
      dsimp only [A, B]
      have h := CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app
        (t.naturality u.toLoc) A0.snd
      calc (q.app ⟨b'⟩).toFunctor.map
              ((t.naturality u.toLoc).inv.toNatTrans.app A0.snd) ≫
            (q.app ⟨b'⟩).toFunctor.map
              ((t.naturality u.toLoc).hom.toNatTrans.app A0.snd)
          = (q.app ⟨b'⟩).toFunctor.map
              (((t.naturality u.toLoc).inv.toNatTrans.app A0.snd) ≫
                ((t.naturality u.toLoc).hom.toNatTrans.app A0.snd)) :=
              (CategoryTheory.Functor.map_comp _ _ _).symm
        _ = (q.app ⟨b'⟩).toFunctor.map (𝟙 _) := by rw [h]
        _ = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    have hAC : A ≫ C = 𝟙 _ := by
      dsimp only [A, C]
      rw [← Category.assoc, ← hcomp_e0]
      exact e0.hom_inv_id
    calc B = B ≫ 𝟙 _ := (Category.comp_id B).symm
      _ = B ≫ (A ≫ C) := by rw [hAC]
      _ = (B ≫ A) ≫ C := (Category.assoc _ _ _).symm
      _ = C := by rw [hBA, Category.id_comp]
  have hAm_q : (q.app ⟨b'⟩).toFunctor.map Am.iso.hom =
      (secIsoAt hsq b' Am.fst).hom ≫ e0.inv := by
    rw [hAm_iso]
    simp only [CategoryTheory.Functor.map_comp]
    rw [ht_rel]
    let α := (q.app ⟨b'⟩).toFunctor.map
      ((s.naturality u.toLoc).hom.toNatTrans.app A0.fst)
    let β := (q.app ⟨b'⟩).toFunctor.map
      ((P.toSchPseudofunctor.map u.toLoc).toFunctor.map A0.iso.hom)
    let γ := (qNat tx).hom
    let δ := e0.inv
    change α ≫ β ≫ γ ≫ δ = (secIsoAt hsq b' Am.fst).hom ≫ δ
    calc α ≫ β ≫ γ ≫ δ
        = α ≫ (β ≫ γ) ≫ δ := by
          exact (congrArg (fun m => α ≫ m) (Category.assoc β γ δ)).symm
      _ = α ≫ ((qNat sx).hom ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((q.app ⟨b⟩).toFunctor.map A0.iso.hom)) ≫ δ := by rw [hq_nat]
      _ = α ≫ ((qNat sx).hom ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((secIsoAt hsq b A0.fst).hom)) ≫ δ := by rw [hA0q]
      _ = (α ≫ (qNat sx).hom ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((secIsoAt hsq b A0.fst).hom)) ≫ δ := by
          exact (Category.assoc α ((qNat sx).hom ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((secIsoAt hsq b A0.fst).hom)) δ).symm
      _ = (secIsoAt hsq b' (X.toSchPseudofunctor.map u.toLoc |>.toFunctor.obj A0.fst)).hom ≫ δ := by
          have hbc' : α ≫ (qNat sx).hom ≫
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((secIsoAt hsq b A0.fst).hom) =
              (secIsoAt hsq b'
                ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj A0.fst)).hom := by
            simpa only [qNat, qNatIso, sx, α, CategoryTheory.Iso.app_hom,
              CategoryTheory.Cat.Hom.toNatIso_hom] using
              secIsoAt_base_change hsq u A0.fst
          rw [hbc']
      _ = (secIsoAt hsq b' Am.fst).hom ≫ δ := rfl
  have hA1q' : (q.app ⟨b'⟩).toFunctor.map A1.iso.hom =
      (secIsoAt hsq b' A1.fst).hom := hA1q
  let θ : (s.app ⟨b'⟩).toFunctor.obj Am.fst ≅
      (t.app ⟨b'⟩).toFunctor.obj A1.snd :=
    (s.app ⟨b'⟩).toFunctor.mapIso e_l ≪≫ A1.iso
  let φ : (s.app ⟨b'⟩).toFunctor.obj Am.fst ≅
      (t.app ⟨b'⟩).toFunctor.obj A1.snd :=
    Am.iso ≪≫ (t.app ⟨b'⟩).toFunctor.mapIso e_r
  have hθq : (q.app ⟨b'⟩).toFunctor.map θ.hom =
      (secIsoAt hsq b' Am.fst).hom ≫ e_l.hom := by
    change (q.app ⟨b'⟩).toFunctor.map
      ((s.app ⟨b'⟩).toFunctor.map e_l.hom ≫ A1.iso.hom) = _
    rw [CategoryTheory.Functor.map_comp, hA1q]
    exact secIsoAt_naturality hsq b' e_l.hom
  have he_rmap : (q.app ⟨b'⟩).toFunctor.map
        ((t.app ⟨b'⟩).toFunctor.map e_r.hom) = eqToHom hX.symm := by
    have he_r_hom : e_r.hom = eqToHom hEqSnd.symm := rfl
    rw [he_r_hom]
    change ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b'⟩).toFunctor.map
      (eqToHom hEqSnd.symm) = eqToHom hX.symm
    rw [CategoryTheory.eqToHom_map]
  have hφq : (q.app ⟨b'⟩).toFunctor.map φ.hom =
      (secIsoAt hsq b' Am.fst).hom ≫ e_l.hom := by
    change (q.app ⟨b'⟩).toFunctor.map
      (Am.iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map e_r.hom) = _
    rw [CategoryTheory.Functor.map_comp, hAm_q, he_rmap]
    rw [Category.assoc]
    rfl
  have hθφ : θ = φ :=
    secTheta_unique_gen s q hsq t R b' Am.fst A1.snd e_l θ φ hθq hφq
  have hhom : (s.app ⟨b'⟩).toFunctor.map e_l.hom ≫ A1.iso.hom =
      Am.iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map e_r.hom := by
    simpa only [θ, φ, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
      using congrArg Iso.hom hθφ
  exact hhom

/-- The comparison functor between the discrete fibres of the equalizer presheaf and the
categorical pullback `X ×_P h_T`. -/
noncomputable abbrev secEquivFunctor {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) :
    (Pseudofunctor.ofPresheaf.{u + 1}
      (equalizer (secSectionOne t q R)
        (secSectionTwo s q hsq t R))).obj ⟨b⟩ ⥤
      CategoricalPullback (s.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  CategoryTheory.ULift.downFunctor ⋙
    Discrete.functor (fun x : (equalizer (secSectionOne t q R)
        (secSectionTwo s q hsq t R)).obj b => secEquivObj s q hsq t R b x)

/-- Naturality of the comparison functor `secEquivFunctor` along `u : b ⟶ b'`. -/
noncomputable def secEquivNaturality {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    let E := equalizer (secSectionOne t q R) (secSectionTwo s q hsq t R)
    ((Pseudofunctor.ofPresheaf.{u + 1} E).map u.toLoc).toFunctor ⋙
        secEquivFunctor s q hsq t R b' ≅
      secEquivFunctor s q hsq t R b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} s t u := by
  intro E
  refine NatIso.ofComponents (fun X =>
    (secEquivNatComponent s q hsq t R u
      (Pseudofunctor.ofPresheaf.objEquiv (P := E) b X)).symm) ?_
  intro X Y f
  haveI : Subsingleton
      ((((Pseudofunctor.ofPresheaf.{u + 1} E).map u.toLoc).toFunctor ⋙
        secEquivFunctor s q hsq t R b').obj X ⟶
       ((secEquivFunctor s q hsq t R b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} s t u)).obj Y) :=
    secSectionThin s q hsq t b' _ _
  exact Subsingleton.elim _ _

theorem secEquivFunctor_faithful {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) :
    (secEquivFunctor s q hsq t R b).Faithful := by
  constructor
  intro X Y f g _
  exact Subsingleton.elim f g

theorem secEquivFunctor_full {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) :
    (secEquivFunctor s q hsq t R b).Full := by
  constructor
  intro Xs Ys f
  let E := equalizer (secSectionOne t q R) (secSectionTwo s q hsq t R)
  let x := Pseudofunctor.ofPresheaf.objEquiv (P := E) b Xs
  let y := Pseudofunctor.ofPresheaf.objEquiv (P := E) b Ys
  let gx := (equalizer.ι (secSectionOne t q R)
    (secSectionTwo s q hsq t R)).app b x
  let gy := (equalizer.ι (secSectionOne t q R)
    (secSectionTwo s q hsq t R)).app b y
  have hfst : (secEquivObj s q hsq t R b x).snd = secTg T b gx := rfl
  have hsndY : (secEquivObj s q hsq t R b y).snd = secTg T b gy := rfl
  have hobjX : (secEquivFunctor s q hsq t R b).obj Xs =
      secEquivObj s q hsq t R b x := rfl
  have hobjY : (secEquivFunctor s q hsq t R b).obj Ys =
      secEquivObj s q hsq t R b y := rfl
  have hdisc : (secEquivObj s q hsq t R b x).snd =
      (secEquivObj s q hsq t R b y).snd := by
    haveI : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) := by
      dsimp only [schemeStack]
      infer_instance
    exact IsDiscrete.eq_of_hom f.snd
  have hg : gx = gy := by
    have h := hdisc
    rw [hfst, hsndY] at h
    exact congrArg (fun o => o.down.as) h
  have hxy : x = y := by
    haveI : Mono ((equalizer.ι (secSectionOne t q R)
        (secSectionTwo s q hsq t R)).app b) :=
      (NatTrans.mono_iff_mono_app (f := equalizer.ι (secSectionOne t q R)
        (secSectionTwo s q hsq t R))).mp inferInstance b
    exact CategoryTheory.injective_of_mono ((equalizer.ι (secSectionOne t q R)
      (secSectionTwo s q hsq t R)).app b) hg
  have hXY : Xs = Ys := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := E) b).injective
    exact hxy
  refine ⟨eqToHom hXY, ?_⟩
  haveI : Subsingleton ((secEquivFunctor s q hsq t R b).obj Xs ⟶
      (secEquivFunctor s q hsq t R b).obj Ys) :=
    secSectionThin s q hsq t b _ _
  exact Subsingleton.elim _ _

theorem secEquivFunctor_essSurj {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) :
    (secEquivFunctor s q hsq t R b).EssSurj := by
  constructor
  intro c
  obtain ⟨x, ⟨e⟩⟩ := secObj_essSurj s q hsq t R b c
  refine ⟨ULift.up (Discrete.mk x), ?_⟩
  change Nonempty (secEquivObj s q hsq t R b x ≅ c)
  exact ⟨e⟩

theorem secEquivFunctor_isEquivalence {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (b : Scheme.{u}ᵒᵖ) :
    (secEquivFunctor s q hsq t R b).IsEquivalence where
  faithful := secEquivFunctor_faithful s q hsq t R b
  full := secEquivFunctor_full s q hsq t R b
  essSurj := secEquivFunctor_essSurj s q hsq t R b


/-- The equalizer presheaf of the two canonical sections represents `X ×_P h_T`. -/
noncomputable abbrev secSpaceRep {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (hR : IsSeparatedHom R.toBase) : SpaceRep s t where
  space := equalizer (secSectionOne t q R) (secSectionTwo s q hsq t R)
  isAlgebraicSpace := isAlgebraicSpace_equalizer_of_isSeparatedHom R.toBase hR
    (secSectionOne t q R) (secSectionTwo s q hsq t R) (secSections_base_eq s q hsq t R)
  equiv := secEquivFunctor s q hsq t R
  isEquivalence := secEquivFunctor_isEquivalence s q hsq t R
  naturality {b b'} u := secEquivNaturality s q hsq t R u

/-- The structure morphism of the representation `secSpaceRep` is the equalizer inclusion. -/
theorem secSpaceRep_toBase {T : Scheme.{u}} {X P : StackInGroupoids.{u}}
    (s : StackInGroupoids.Hom X P) (q : StackInGroupoids.Hom P X)
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (hR : IsSeparatedHom R.toBase) :
    (secSpaceRep s q hsq t R hR).toBase =
      equalizer.ι (secSectionOne t q R) (secSectionTwo s q hsq t R) := by
  ext b x
  simp only [SpaceRep.toBase_app, secSpaceRep, secEquivFunctor, secEquivObj]
  rfl

/-- A section of a representable separated morphism of stacks in groupoids is a closed
immersion. -/
theorem isClosedImmersion_of_isSeparated_section_stack {X P : StackInGroupoids.{u}}
    {s : StackInGroupoids.Hom X P} {q : StackInGroupoids.Hom P X}
    (hsq : Pseudofunctor.StrongTrans.vcomp s q ≅
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (hq : IsRepresentableWith IsSeparatedHom q) :
    IsClosedImmersion s := by
  have hq' := (isRepresentableWith_iff q).mp hq
  refine (isRepresentableWith_iff s).mpr ⟨hq'.2.1, hq'.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hq'.2.2 T (Pseudofunctor.StrongTrans.vcomp t q)
  refine ⟨secSpaceRep s q hsq t R hR, ?_⟩
  rw [secSpaceRep_toBase]
  exact isClosedImmersion_equalizer_ι_of_isSeparatedHom R.toBase hR
    (secSectionOne t q R) (secSectionTwo s q hsq t R)
    (secSections_base_eq s q hsq t R)

end HodgeAtoms.Stack

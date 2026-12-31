module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.bicategory_square_cells
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public noncomputable section

open CategoryTheory CategoryTheory.Pseudofunctor Opposite Limits AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.style.haveILetI false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqCell" h:arg =>
  @CategoryTheory.eqToIso (@Quiver.Hom SchPseudofunctor _ _ _)
    (Bicategory.homCategory (B := SchPseudofunctor) _ _) _ _ h

@[local simp]
lemma comp_strongTrans_app {F G : SchPseudofunctor.{u}}
    {f g h : F ⟶ G} (α : f ⟶ g) (β : g ⟶ h)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((α ≫ β).as.app V).toNatTrans.app x) =
      ((α.as.app V).toNatTrans.app x) ≫ ((β.as.app V).toNatTrans.app x) := rfl

@[local simp]
lemma comp_strongTrans_app_alt {F G : SchPseudofunctor.{u}}
    {f g h : F ⟶ G}
    (α : @Quiver.Hom (F ⟶ G) (Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)).toQuiver f g)
    (β : @Quiver.Hom (F ⟶ G) (Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)).toQuiver g h)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((α ≫ β).as.app V).toNatTrans.app x) =
      ((α.as.app V).toNatTrans.app x) ≫ ((β.as.app V).toNatTrans.app x) := rfl

@[local simp]
lemma eqToHom_strongTrans_app {F G : SchPseudofunctor.{u}}
    {f g : F ⟶ G} (h : f = g)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((eqToHom h).as.app V).toNatTrans.app x) =
      eqToHom (congrArg (fun φ => (φ.app V).toFunctor.obj x) h) := by
  subst h; rfl

@[local simp]
lemma eqToHom_strongTrans_app_alt {F G : SchPseudofunctor.{u}}
    {f g : F ⟶ G} (h : f = g)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((@CategoryTheory.eqToHom (F ⟶ G)
        (Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)).toCategoryStruct f g h).as.app V).toNatTrans.app x) =
      eqToHom (congrArg (fun φ => (φ.app V).toFunctor.obj x) h) := by
  subst h; rfl

@[local simp]
lemma bicategory_associator_hom_app {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((α_ f g h).hom.as.app V).toNatTrans.app x) = 𝟙 _ := rfl

@[local simp]
lemma bicategory_associator_inv_app {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((α_ f g h).symm.hom.as.app V).toNatTrans.app x) = 𝟙 _ := rfl

@[local simp]
lemma strongTrans_associator_hom_app {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((Pseudofunctor.StrongTrans.associator f g h).hom.as.app V).toNatTrans.app x) = 𝟙 _ := rfl

@[local simp]
lemma strongTrans_associator_inv_app {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    (((Pseudofunctor.StrongTrans.associator f g h).symm.hom.as.app V).toNatTrans.app x) = 𝟙 _ := rfl

lemma schIso_ext {F G : SchPseudofunctor.{u}} {f g : F ⟶ G} {α β : f ≅ g}
    (h : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V),
      ((α.hom.as.app V).toNatTrans).app x = ((β.hom.as.app V).toNatTrans).app x) :
    α = β := by
  apply Iso.ext
  ext V x
  exact h V x

lemma actionProduct_schCell_ext {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    {K : StackInGroupoids.{u}}
    {φ₁ φ₂ : K.toSchPseudofunctor ⟶ (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor}
    (α β : φ₁ ≅ φ₂)
    (h : Bicategory.whiskerRightIso α (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      Bicategory.whiskerRightIso β (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))) :
    α = β :=
  actionProduct_cell_ext G α β h

theorem actionProductLiftOfSchemes_congr {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S} (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} {g₁ g₂ : T ⟶ G.X.left} {x₁ x₂ : T ⟶ W.U}
    (hg : g₁ = g₂) (hx : x₁ = x₂)
    (h₁ : g₁ ≫ G.X.hom = x₁ ≫ schemeChartToBase W (OnBase X).toBase)
    (h₂ : g₂ ≫ G.X.hom = x₂ ≫ schemeChartToBase W (OnBase X).toBase) :
    actionProductLiftOfSchemes G W g₁ x₁ h₁ = actionProductLiftOfSchemes G W g₂ x₂ h₂ := by
  subst hg; subst hx; rfl

lemma tripDomLiftOfSchemes_congr {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S} (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} {g₁ g₁' g₂ g₂' : T ⟶ G.X.left} {x x' : T ⟶ W.U}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (hx : x = x')
    (h₁ : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) (h₁' : g₁' ≫ G.X.hom = g₂' ≫ G.X.hom)
    (h₂ : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase)
    (h₂' : g₁' ≫ G.X.hom = x' ≫ schemeChartToBase W (OnBase X).toBase) :
    tripDomLiftOfSchemes G W g₁ g₂ x h₁ h₂ = tripDomLiftOfSchemes G W g₁' g₂' x' h₁' h₂' := by
  subst hg₁; subst hg₂; subst hx; rfl

/-! ### Bicategorical algebra helpers for `SchPseudofunctor` -/

lemma sch_comp_assoc {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  strongTrans_vcomp_assoc f g h

lemma whiskerRightIso_trans {F G H : SchPseudofunctor.{u}}
    {f g h : F ⟶ G} (α : f ≅ g) (β : g ≅ h) (k : G ⟶ H) :
    Bicategory.whiskerRightIso (α ≪≫ β) k =
      Bicategory.whiskerRightIso α k ≪≫ Bicategory.whiskerRightIso β k := by
  apply schIso_ext; intro V x
  exact (k.app V).toFunctor.map_comp _ _

lemma whiskerLeftIso_trans {F G H : SchPseudofunctor.{u}}
    (k : F ⟶ G) {f g h : G ⟶ H} (α : f ≅ g) (β : g ≅ h) :
    Bicategory.whiskerLeftIso k (α ≪≫ β) =
      Bicategory.whiskerLeftIso k α ≪≫ Bicategory.whiskerLeftIso k β := by
  apply schIso_ext; intro V x; rfl

lemma whiskerRightIso_symm {F G H : SchPseudofunctor.{u}}
    {f g : F ⟶ G} (α : f ≅ g) (k : G ⟶ H) :
    Bicategory.whiskerRightIso α.symm k = (Bicategory.whiskerRightIso α k).symm := by
  apply schIso_ext; intro V x; rfl

lemma whiskerLeftIso_symm {F G H : SchPseudofunctor.{u}}
    (k : F ⟶ G) {f g : G ⟶ H} (α : f ≅ g) :
    Bicategory.whiskerLeftIso k α.symm = (Bicategory.whiskerLeftIso k α).symm := by
  apply schIso_ext; intro V x; rfl

lemma whiskerRightIso_eqToIso {F G H : SchPseudofunctor.{u}}
    {f g : F ⟶ G} (p : f = g) (k : G ⟶ H) :
    Bicategory.whiskerRightIso (eqCell p) k = eqCell (congrArg (· ≫ k) p) := by
  subst p; apply schIso_ext; intro V x
  exact (k.app V).toFunctor.map_id _

lemma whiskerLeftIso_eqToIso {F G H : SchPseudofunctor.{u}}
    (k : F ⟶ G) {f g : G ⟶ H} (p : f = g) :
    Bicategory.whiskerLeftIso k (eqCell p) = eqCell (congrArg (k ≫ ·) p) := by
  subst p; apply schIso_ext; intro V x; rfl

lemma strongTrans_associator_eq {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K) :
    Pseudofunctor.StrongTrans.associator f g h = eqCell (sch_comp_assoc f g h) := by
  apply schIso_ext; intro V x
  simp only [eqToIso.hom, eqToHom_strongTrans_app, eqToHom_refl]
  rfl

lemma whisker_comp_left {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) {h₁ h₂ : H ⟶ K} (α : h₁ ≅ h₂) :
    Bicategory.whiskerLeftIso (f ≫ g) α =
      eqCell (sch_comp_assoc f g h₁) ≪≫
      Bicategory.whiskerLeftIso f (Bicategory.whiskerLeftIso g α) ≪≫
      eqCell (sch_comp_assoc f g h₂).symm := by
  apply schIso_ext; intro V x
  simp only [Bicategory.whiskerLeftIso, Iso.trans_hom, eqToIso.hom, comp_strongTrans_app,
    eqToHom_strongTrans_app, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma whisker_comp_right {F G H K : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) (g : G ⟶ H) (h : H ⟶ K) :
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso α g) h =
      eqCell (sch_comp_assoc f₁ g h) ≪≫
      Bicategory.whiskerRightIso α (g ≫ h) ≪≫
      eqCell (sch_comp_assoc f₂ g h).symm := by
  apply schIso_ext; intro V x
  simp only [Bicategory.whiskerRightIso, Iso.trans_hom, eqToIso.hom, comp_strongTrans_app,
    eqToHom_strongTrans_app, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma whiskerLeft_whiskerRight {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) {g₁ g₂ : G ⟶ H} (α : g₁ ≅ g₂) (h : H ⟶ K) :
    Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso f α) h =
      eqCell (sch_comp_assoc f g₁ h) ≪≫
      Bicategory.whiskerLeftIso f (Bicategory.whiskerRightIso α h) ≪≫
      eqCell (sch_comp_assoc f g₂ h).symm := by
  apply schIso_ext; intro V x
  simp only [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, Iso.trans_hom, eqToIso.hom,
    comp_strongTrans_app, eqToHom_strongTrans_app, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma whiskerRight_congr {F G K : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {k₁ k₂ : G ⟶ K} (hk : k₁ = k₂) :
    Bicategory.whiskerRightIso α k₁ =
      eqCell (congrArg (f₁ ≫ ·) hk) ≪≫
      Bicategory.whiskerRightIso α k₂ ≪≫
      eqCell (congrArg (f₂ ≫ ·) hk.symm) := by
  subst hk; apply schIso_ext; intro V x
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma whiskerRight_whiskerRight_eq {F G H₁ H₂ K : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) (g₁ : G ⟶ H₁) (h₁ : H₁ ⟶ K)
    (g₂ : G ⟶ H₂) (h₂ : H₂ ⟶ K) (hk : g₁ ≫ h₁ = g₂ ≫ h₂) :
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso α g₁) h₁ =
      eqCell ((sch_comp_assoc f₁ g₁ h₁).trans
          ((congrArg (f₁ ≫ ·) hk).trans (sch_comp_assoc f₁ g₂ h₂).symm)) ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerRightIso α g₂) h₂ ≪≫
      eqCell ((sch_comp_assoc f₂ g₂ h₂).trans
          ((congrArg (f₂ ≫ ·) hk.symm).trans (sch_comp_assoc f₂ g₁ h₁).symm)) := by
  rw [whisker_comp_right, whisker_comp_right, whiskerRight_congr α hk]
  apply schIso_ext; intro V x
  simp only [Iso.trans_hom, eqToIso.hom, comp_strongTrans_app, eqToHom_strongTrans_app,
    eqToHom_trans_assoc, Category.assoc, eqToHom_trans]

lemma whiskerRight_whiskerRight_eq_single {F G H K : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) (g : G ⟶ H) (h : H ⟶ K) (k : G ⟶ K)
    (hk : g ≫ h = k) :
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso α g) h =
      eqCell ((sch_comp_assoc f₁ g h).trans (congrArg (f₁ ≫ ·) hk)) ≪≫
      Bicategory.whiskerRightIso α k ≪≫
      eqCell ((congrArg (f₂ ≫ ·) hk.symm).trans (sch_comp_assoc f₂ g h).symm) := by
  rw [whisker_comp_right, whiskerRight_congr α hk]
  apply schIso_ext; intro V x
  simp only [Iso.trans_hom, eqToIso.hom, comp_strongTrans_app, eqToHom_strongTrans_app,
    eqToHom_trans_assoc, Category.assoc, eqToHom_trans]

lemma whiskerRight_whiskerRight_eq_id {F G H : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) (g : G ⟶ H) (h : H ⟶ G)
    (hk : g ≫ h = Pseudofunctor.StrongTrans.id G) :
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso α g) h =
      eqCell ((sch_comp_assoc f₁ g h).trans (congrArg (f₁ ≫ ·) hk)) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor f₁) ≪≫
      α ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor f₂).symm ≪≫
      eqCell ((congrArg (f₂ ≫ ·) hk.symm).trans (sch_comp_assoc f₂ g h).symm) := by
  rw [whisker_comp_right, whiskerRight_congr α hk]
  have key : (α ▷ᵢ Pseudofunctor.StrongTrans.id G).hom =
      (Pseudofunctor.StrongTrans.rightUnitor f₁).hom ≫ α.hom ≫
        (Pseudofunctor.StrongTrans.rightUnitor f₂).symm.hom :=
    Bicategory.whiskerRight_id α.hom
  apply schIso_ext; intro V x
  simp only [Iso.trans_hom, eqToIso.hom, key, comp_strongTrans_app,
    eqToHom_strongTrans_app, eqToHom_trans_assoc, Category.assoc, eqToHom_trans]

lemma cell_interchange {F G H : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {g₁ g₂ : G ⟶ H} (β : g₁ ≅ g₂) :
    Bicategory.whiskerRightIso α g₁ ≪≫ Bicategory.whiskerLeftIso f₂ β =
      Bicategory.whiskerLeftIso f₁ β ≪≫ Bicategory.whiskerRightIso α g₂ := by
  apply schIso_ext; intro V x
  exact (β.hom.as.app V).toNatTrans.naturality ((α.hom.as.app V).toNatTrans.app x)

lemma whiskerRight_whiskerRight_of_iso {F G H₁ H₂ K : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) (g₁ : G ⟶ H₁) (h₁ : H₁ ⟶ K)
    (g₂ : G ⟶ H₂) (h₂ : H₂ ⟶ K) (γ₁ : g₁ ≫ h₁ ≅ g₂ ≫ h₂) :
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso α g₁) h₁ =
      eqCell (sch_comp_assoc f₁ g₁ h₁) ≪≫
      Bicategory.whiskerLeftIso f₁ γ₁ ≪≫
      eqCell (sch_comp_assoc f₁ g₂ h₂).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerRightIso α g₂) h₂ ≪≫
      eqCell (sch_comp_assoc f₂ g₂ h₂) ≪≫
      Bicategory.whiskerLeftIso f₂ γ₁.symm ≪≫
      eqCell (sch_comp_assoc f₂ g₁ h₁).symm := by
  have hmid : Bicategory.whiskerRightIso α (g₁ ≫ h₁) =
      Bicategory.whiskerLeftIso f₁ γ₁ ≪≫
      Bicategory.whiskerRightIso α (g₂ ≫ h₂) ≪≫
      Bicategory.whiskerLeftIso f₂ γ₁.symm := by
    have hci := cell_interchange α γ₁
    calc Bicategory.whiskerRightIso α (g₁ ≫ h₁)
        = Bicategory.whiskerRightIso α (g₁ ≫ h₁) ≪≫
            (Bicategory.whiskerLeftIso f₂ γ₁ ≪≫ Bicategory.whiskerLeftIso f₂ γ₁.symm) := by
          rw [← whiskerLeftIso_trans, Iso.self_symm_id]
          apply schIso_ext; intro V x; simp
      _ = (Bicategory.whiskerRightIso α (g₁ ≫ h₁) ≪≫ Bicategory.whiskerLeftIso f₂ γ₁) ≪≫
            Bicategory.whiskerLeftIso f₂ γ₁.symm := (Iso.trans_assoc _ _ _).symm
      _ = (Bicategory.whiskerLeftIso f₁ γ₁ ≪≫ Bicategory.whiskerRightIso α (g₂ ≫ h₂)) ≪≫
            Bicategory.whiskerLeftIso f₂ γ₁.symm := by rw [hci]
      _ = _ := Iso.trans_assoc _ _ _
  rw [whisker_comp_right α g₁ h₁, whisker_comp_right α g₂ h₂, hmid]
  apply schIso_ext; intro V x
  simp only [Iso.trans_hom, eqToIso.hom, comp_strongTrans_app, eqToHom_strongTrans_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

lemma whiskerRight_of_bicategoryPaste_eq {B : Type*} [Bicategory B]
    {F X F₁ X₁ F₂ X₂ : B} {i : F ⟶ X} {f : X₁ ⟶ X}
    {g : F₁ ⟶ F} {i₁ : F₁ ⟶ X₁} {f₁ : X₂ ⟶ X₁} {g₁ : F₂ ⟶ F₁} {i₂ : F₂ ⟶ X₂}
    (c : g ≫ i ≅ i₁ ≫ f) (c₁ : g₁ ≫ i₁ ≅ i₂ ≫ f₁) (t : (g₁ ≫ g) ≫ i ≅ i₂ ≫ f₁ ≫ f)
    (h : bicategoryPaste c c₁ = t) :
    Bicategory.whiskerRightIso c₁ f = bicategoryUnpaste c t := by
  subst h
  ext
  simp [bicategoryPaste, bicategoryUnpaste]

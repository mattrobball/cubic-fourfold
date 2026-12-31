module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.sourceAugmentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X' S' : StackInGroupoids.{u}}
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' t') Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalSite" => SimplicialSpaceEtaleSite DM
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom

/-- Compose a chart of an arbitrary represented diagram level with its
model augmentation to the source stack. An `abbrev`: a transparent name for
this composite, exactly as the atlas version `relativeCechEtaleObjectAugmentation`
is exposed. -/
abbrev relativeCechEtaleObjectAugmentation_ofModels (U : DMTotalSite) :
    (ofAlgSpace U.obj.left).toSchPseudofunctor ⟶ X'.toSchPseudofunctor :=
  SpaceMap U.obj.hom.hom ≫ relativeCechSourceAugmentation_ofModels f' t' Am eAm U.obj.right

set_option backward.isDefEq.respectTransparency false in
/-- The square of a morphism in the total chart site of an arbitrary
represented diagram induces the comparison between the two composites to
the source stack. -/
def relativeCechEtaleAugmentationNaturality_ofModels
    {U V : DMTotalSite} (r : U ⟶ V) :
    relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm U ≅
      SpaceMap r.hom.left.hom ≫ relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm V := by
  let e := relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right
  let p := U.obj.hom.hom
  let q := V.obj.hom.hom
  let g := r.hom.left.hom
  let k := ((DM).map r.hom.right).hom
  let v := relativeCechSourceAugmentation_ofModels f' t' Am eAm V.obj.right
  have hw : p ≫ k = g ≫ q := (congrArg InducedCategory.Hom.hom r.hom.w).symm
  have h : SpaceMap p ≫ SpaceMap k ≅ SpaceMap g ≫ SpaceMap q :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp p k).symm ≪≫
      eqToIso (congrArg (fun x => SpaceMap x) hw) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp g q
  exact whiskerLeftIso (SpaceMap p) e.symm ≪≫ (associator (SpaceMap p) (SpaceMap k) v).symm ≪≫
    whiskerRightIso h v ≪≫ associator (SpaceMap g) (SpaceMap q) v

/-- Unfolding equation of `relativeCechEtaleAugmentationNaturality_ofModels`. -/
theorem relativeCechEtaleAugmentationNaturality_ofModels_eq
    {U V : DMTotalSite} (r : U ⟶ V) :
    relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r =
      whiskerLeftIso (SpaceMap U.obj.hom.hom)
          (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).symm ≪≫
        (associator (SpaceMap U.obj.hom.hom) (SpaceMap ((DM).map r.hom.right).hom)
          (relativeCechSourceAugmentation_ofModels f' t' Am eAm V.obj.right)).symm ≪≫
        whiskerRightIso
          ((CategoryTheory.Pseudofunctor.ofPresheafMapComp U.obj.hom.hom
              ((DM).map r.hom.right).hom).symm ≪≫
            eqToIso (congrArg (fun x => SpaceMap x)
              (congrArg InducedCategory.Hom.hom r.hom.w).symm) ≪≫
            CategoryTheory.Pseudofunctor.ofPresheafMapComp r.hom.left.hom V.obj.hom.hom)
          (relativeCechSourceAugmentation_ofModels f' t' Am eAm V.obj.right) ≪≫
        associator (SpaceMap r.hom.left.hom) (SpaceMap V.obj.hom.hom)
          (relativeCechSourceAugmentation_ofModels f' t' Am eAm V.obj.right) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise description of the arbitrary-model augmentation naturality
2-cell along a morphism of the total site. -/
theorem relativeCechEtaleAugmentationNaturality_ofModels_app
    {U₁ U₂ : DMTotalSite} (r_site : U₁ ⟶ U₂)
    (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : U₁.obj.left.obj.obj T.as) :
    ∃ k : ULift.up (Discrete.mk (((DM).map r_site.hom.right).hom.app T.as (U₁.obj.hom.hom.app T.as x))) ⟶
        ULift.up (Discrete.mk (U₂.obj.hom.hom.app T.as (r_site.hom.left.hom.app T.as x))),
      ((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r_site).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
        ((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r_site.hom.right).inv.as.app T).toNatTrans.app
            ⟨⟨U₁.obj.hom.hom.app T.as x⟩⟩ ≫
          ((relativeCechSourceAugmentation_ofModels f' t' Am eAm U₂.obj.right).app T).toFunctor.map k := by
  let hw : U₁.obj.hom.hom ≫ ((DM).map r_site.hom.right).hom = r_site.hom.left.hom ≫ U₂.obj.hom.hom :=
    (congrArg InducedCategory.Hom.hom r_site.hom.w).symm
  let h : HodgeAtoms.Stack.ofPresheafHom U₁.obj.hom.hom ≫
        HodgeAtoms.Stack.ofPresheafHom ((DM).map r_site.hom.right).hom ≅
      HodgeAtoms.Stack.ofPresheafHom r_site.hom.left.hom ≫
        HodgeAtoms.Stack.ofPresheafHom U₂.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp U₁.obj.hom.hom
      ((DM).map r_site.hom.right).hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m) hw) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp r_site.hom.left.hom U₂.obj.hom.hom
  refine ⟨(h.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩, ?_⟩
  have hgen : ∀ (e : HodgeAtoms.Stack.ofPresheafHom ((DM).map r_site.hom.right).hom ≫
          relativeCechSourceAugmentation_ofModels f' t' Am eAm U₂.obj.right ≅
        relativeCechSourceAugmentation_ofModels f' t' Am eAm U₁.obj.right),
      (((Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom U₁.obj.hom.hom) e.symm ≪≫
        (Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom U₁.obj.hom.hom)
          (HodgeAtoms.Stack.ofPresheafHom ((DM).map r_site.hom.right).hom)
          (relativeCechSourceAugmentation_ofModels f' t' Am eAm U₂.obj.right)).symm ≪≫
        Bicategory.whiskerRightIso h (relativeCechSourceAugmentation_ofModels f' t' Am eAm U₂.obj.right) ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom r_site.hom.left.hom)
          (HodgeAtoms.Stack.ofPresheafHom U₂.obj.hom.hom)
          (relativeCechSourceAugmentation_ofModels f' t' Am eAm U₂.obj.right)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
      (e.inv.as.app T).toNatTrans.app ⟨⟨U₁.obj.hom.hom.app T.as x⟩⟩ ≫
        ((relativeCechSourceAugmentation_ofModels f' t' Am eAm U₂.obj.right).app T).toFunctor.map
          ((h.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) := by
    intro e
    dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app, Cat.associator_hom_app]
    erw [Category.comp_id, Category.id_comp]
  rw [relativeCechEtaleAugmentationNaturality_ofModels_eq f' t' Am eAm r_site]
  exact hgen (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r_site.hom.right)

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise composition law for the arbitrary-model étale augmentation
naturality 2-cells on the total relative Čech site. -/
theorem relativeCechEtaleAugmentationNaturality_ofModels_comp_app
    {U W Z : DMTotalSite}
    (r : U ⟶ W) (s : W ⟶ Z)
    (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T) :
    (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (r ≫ s)).hom.as.app T).toNatTrans.app x) =
    (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r).hom.as.app T).toNatTrans.app x) ≫
    (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm s).hom.as.app T).toNatTrans.app
      (((HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom).app T).toFunctor.obj x)) := by
  have hDiscrete :
      ∀ {Y : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
        (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        {p q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj S₀} (a b : p ⟶ q), a = b := by
    intro Y S₀ p q a b
    rcases a with ⟨a⟩
    rfl
  have hAugApp :
      ∀ {U₀ W₀ A₀ B₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
        (p : U₀ ⟶ A₀) (q : W₀ ⟶ B₀) (g : U₀ ⟶ W₀) (km : A₀ ⟶ B₀)
        (v : (ofAlgSpace B₀).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
        {u_aug : (ofAlgSpace A₀).toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
        (e : HodgeAtoms.Stack.ofPresheafHom km.hom ≫ v ≅ u_aug)
        (h : HodgeAtoms.Stack.ofPresheafHom p.hom ≫
            HodgeAtoms.Stack.ofPresheafHom km.hom ≅
          HodgeAtoms.Stack.ofPresheafHom g.hom ≫
            HodgeAtoms.Stack.ofPresheafHom q.hom)
        (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (x₁ : (ofAlgSpace U₀).toSchPseudofunctor.obj S₀),
        (((Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom p.hom) e.symm ≪≫
          (Bicategory.associator
            (HodgeAtoms.Stack.ofPresheafHom p.hom)
            (HodgeAtoms.Stack.ofPresheafHom km.hom) v).symm ≪≫
          Bicategory.whiskerRightIso h v ≪≫
          Bicategory.associator
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (HodgeAtoms.Stack.ofPresheafHom q.hom) v).hom.as.app S₀).toNatTrans.app x₁) =
        ((e.inv.as.app S₀).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom p.hom).app S₀).toFunctor.obj x₁)) ≫
        (v.app S₀).toFunctor.map ((h.hom.as.app S₀).toNatTrans.app x₁) := by
    intro U₀ W₀ A₀ B₀ p q g km v u_aug e h S₀ x₁
    change
      ((e.inv.as.app S₀).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom p.hom).app S₀).toFunctor.obj x₁) ≫
        𝟙 _ ≫
        ((v.app S₀).toFunctor.map ((h.hom.as.app S₀).toNatTrans.app x₁) ≫ 𝟙 _)) = _
    exact congrArg (((e.inv.as.app S₀).toNatTrans.app _) ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _))
  rcases x with ⟨⟨x_raw⟩⟩
  let x : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T := ⟨⟨x_raw⟩⟩
  let D := DM
  let e_r := relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r
  let e_s := relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm s
  let e_rs := relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (r ≫ s)
  let gx := ((HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom).app T).toFunctor.obj x
  let d₁ := relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right
  let d₂ := relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm s.hom.right
  let d₁₂ := relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (r.hom.right ≫ s.hom.right)
  let augW := relativeCechSourceAugmentation_ofModels f' t' Am eAm W.obj.right
  let augZ := relativeCechSourceAugmentation_ofModels f' t' Am eAm Z.obj.right
  let k₁ := D.map r.hom.right
  let k₂ := D.map s.hom.right
  let k₁₂ := D.map (r.hom.right ≫ s.hom.right)
  let x₀ : (D.obj U.obj.right).obj.obj T.as := U.obj.hom.hom.app T.as x_raw
  let k₁x := ((HodgeAtoms.Stack.ofPresheafHom k₁.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩
  let eq_k : ((HodgeAtoms.Stack.ofPresheafHom k₁₂.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩ ⟶
      ((HodgeAtoms.Stack.ofPresheafHom k₂.hom).app T).toFunctor.obj k₁x :=
    eqToHom (congrArg (fun m : D.obj U.obj.right ⟶ D.obj Z.obj.right =>
      ((HodgeAtoms.Stack.ofPresheafHom m.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩)
      (D.map_comp r.hom.right s.hom.right))
  have hd_inv :
      ((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ ((d₂.inv.as.app T).toNatTrans.app k₁x) =
      ((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ (augZ.app T).toFunctor.map eq_k :=
    relativeCechSourceAugmentationNaturality_ofModels_inv_comp_app f' t' Am eAm r.hom.right s.hom.right T x₀
  let h_r : HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom ≫
      HodgeAtoms.Stack.ofPresheafHom k₁.hom ≅
    HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom ≫
      HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp U.obj.hom.hom k₁.hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m)
        (congrArg InducedCategory.Hom.hom r.hom.w).symm) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp r.hom.left.hom W.obj.hom.hom
  let h_s : HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom ≫
      HodgeAtoms.Stack.ofPresheafHom k₂.hom ≅
    HodgeAtoms.Stack.ofPresheafHom s.hom.left.hom ≫
      HodgeAtoms.Stack.ofPresheafHom Z.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp W.obj.hom.hom k₂.hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m)
        (congrArg InducedCategory.Hom.hom s.hom.w).symm) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp s.hom.left.hom Z.obj.hom.hom
  let h_rs : HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom ≫
      HodgeAtoms.Stack.ofPresheafHom k₁₂.hom ≅
    HodgeAtoms.Stack.ofPresheafHom (r ≫ s).hom.left.hom ≫
      HodgeAtoms.Stack.ofPresheafHom Z.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp U.obj.hom.hom k₁₂.hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m)
        (congrArg InducedCategory.Hom.hom (r ≫ s).hom.w).symm) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (r ≫ s).hom.left.hom Z.obj.hom.hom
  have he_r :
      ((e_r.hom.as.app T).toNatTrans.app x) =
      ((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      (augW.app T).toFunctor.map ((h_r.hom.as.app T).toNatTrans.app x) := by
    dsimp only [e_r]
    rw [relativeCechEtaleAugmentationNaturality_ofModels_eq f' t' Am eAm r]
    exact hAugApp U.obj.hom W.obj.hom r.hom.left k₁ augW d₁ h_r T x
  have he_s :
      ((e_s.hom.as.app T).toNatTrans.app gx) =
      ((d₂.inv.as.app T).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom).app T).toFunctor.obj gx)) ≫
      (augZ.app T).toFunctor.map ((h_s.hom.as.app T).toNatTrans.app gx) := by
    dsimp only [e_s]
    rw [relativeCechEtaleAugmentationNaturality_ofModels_eq f' t' Am eAm s]
    exact hAugApp W.obj.hom Z.obj.hom s.hom.left k₂ augZ d₂ h_s T gx
  have he_rs :
      ((e_rs.hom.as.app T).toNatTrans.app x) =
      ((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      (augZ.app T).toFunctor.map ((h_rs.hom.as.app T).toNatTrans.app x) := by
    dsimp only [e_rs]
    rw [relativeCechEtaleAugmentationNaturality_ofModels_eq f' t' Am eAm (r ≫ s)]
    exact hAugApp U.obj.hom Z.obj.hom (r ≫ s).hom.left k₁₂ augZ d₁₂ h_rs T x
  have hnat_d2 :
      (augW.app T).toFunctor.map ((h_r.hom.as.app T).toNatTrans.app x) ≫
        ((d₂.inv.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom).app T).toFunctor.obj gx)) =
      ((d₂.inv.as.app T).toNatTrans.app k₁x) ≫
        (augZ.app T).toFunctor.map
          (((HodgeAtoms.Stack.ofPresheafHom k₂.hom).app T).toFunctor.map
            ((h_r.hom.as.app T).toNatTrans.app x)) :=
    (d₂.inv.as.app T).toNatTrans.naturality ((h_r.hom.as.app T).toNatTrans.app x)
  have hdisc_Z :
      eq_k ≫
      (((HodgeAtoms.Stack.ofPresheafHom k₂.hom).app T).toFunctor.map
        ((h_r.hom.as.app T).toNatTrans.app x)) ≫
      ((h_s.hom.as.app T).toNatTrans.app gx) =
      ((h_rs.hom.as.app T).toNatTrans.app x) :=
    hDiscrete T _ _
  have hrhs :
      (((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ (augW.app T).toFunctor.map ((h_r.hom.as.app T).toNatTrans.app x)) ≫
      (((d₂.inv.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom).app T).toFunctor.obj gx)) ≫
        (augZ.app T).toFunctor.map ((h_s.hom.as.app T).toNatTrans.app gx)) =
      ((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ (augZ.app T).toFunctor.map ((h_rs.hom.as.app T).toNatTrans.app x) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (augZ.app T).toFunctor.map ((h_s.hom.as.app T).toNatTrans.app gx)) hnat_d2).trans
          (Category.assoc _ _ _)))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hd_inv).trans (Category.assoc _ _ _))).trans ?_
    refine congrArg (((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ ·) ?_
    refine (congrArg ((augZ.app T).toFunctor.map eq_k ≫ ·)
      ((augZ.app T).toFunctor.map_comp _ _).symm).trans ?_
    exact (((augZ.app T).toFunctor.map_comp _ _).symm).trans
      (congrArg (augZ.app T).toFunctor.map hdisc_Z)
  exact he_rs.trans (hrhs.symm.trans (congrArg₂ CategoryStruct.comp he_r.symm he_s.symm))


end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

section ArbitrarySource

variable {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
set_option quotPrecheck false in
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
set_option hygiene false in
set_option quotPrecheck false in
local notation "ObjectAug" W:arg => relativeCechEtaleObjectAugmentation hS f hf a W
set_option quotPrecheck false in
local notation "pasteLiftComparison(" g ", " k ", " e ", " ψ ", " w ")" =>
  (e ≪≫ whiskerLeftIso (SpaceMap (g).hom) ψ ≪≫
    (associator (SpaceMap (g).hom) (SpaceMap (k).hom) w).symm ≪≫
    whiskerRightIso
      (show SpaceMap ((g).hom ≫ (k).hom) ≅ SpaceMap (g).hom ≫ SpaceMap (k).hom from
        Pseudofunctor.ofPresheafMapComp (g).hom (k).hom).symm w)

set_option quotPrecheck false in
local notation "SquareProjection" p:arg U:arg =>
  (show (SimplicialSpaceEtaleSite.pullbackObj p U).obj.left ⟶ (U).obj.left from
    ObjectProperty.homMk (pullback.snd ((p).app (U).obj.right).hom (U).obj.hom.hom))

local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "J" => etaleTopology X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t') Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DA" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
set_option hygiene false in
set_option quotPrecheck false in
local notation "TotalSite" => SimplicialSpaceEtaleSite DA
set_option hygiene false in
set_option quotPrecheck false in
local notation "AugAm" => relativeCechSourceAugmentation_ofModels f' t' Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "ObjectAugAm" W:arg => relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm W
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalSite" => SimplicialSpaceEtaleSite DM
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalTopology" => SimplicialSpaceEtaleSite.topology DM

/-- A lift of an arbitrary-model total-site object `W` to an étale object `V`
of the target: a map of algebraic spaces with a comparison of augmentations. -/
abbrev TwistedLiftAm (W : DMTotalSite) (V : Etale) : Type (u + 1) :=
  Σ φ : W.obj.left ⟶ V.V, ObjectAugAm W ≫ h' ≅ SpaceMap φ.hom ≫ V.v

/-- Restrict a twisted lift along a morphism of arbitrary represented source
objects, pasting the augmentation naturality cell. -/
abbrev restrictTwistedAm {W₁ W₂ : DMTotalSite} (r : W₁ ⟶ W₂) {V : Etale}
    (k : TwistedLiftAm f' h' t' Am eAm W₂ V) : TwistedLiftAm f' h' t' Am eAm W₁ V :=
  ⟨r.hom.left ≫ k.1, pasteLiftComparison(r.hom.left, k.1,
    (whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫
      associator (SpaceMap r.hom.left.hom) (ObjectAugAm W₂) h'), k.2, V.v)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the augmentation comparison on a pullback chart at a point:
the hom component is the inverse degreewise comparison at the first pullback
projection of the point, followed by the unprimed degreewise augmentation
applied to the discrete arrow supplied by the pullback condition. -/
theorem relativeCechObjectAugmentationIso_ofModels_app
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅ AugAm n ≫ h')
    (U : SimplicialSpaceEtaleSite DA)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((ofAlgSpace (SimplicialSpaceEtaleSite.pullbackObj π U).obj.left).toSchPseudofunctor).obj W) :
    ∃ k : (((SpaceMap (π.app U.obj.right).hom).app W).toFunctor.obj
          (((SpaceMap (pullback.fst (π.app U.obj.right).hom U.obj.hom.hom)).app W).toFunctor.obj x)) ⟶
        (((SpaceMap U.obj.hom.hom).app W).toFunctor.obj
          (((SpaceMap (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom)).app W).toFunctor.obj x)),
    (((relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U).hom.as.app W).toNatTrans.app x) =
      ((θ U.obj.right).inv.as.app W).toNatTrans.app
          (((SpaceMap (pullback.fst (π.app U.obj.right).hom U.obj.hom.hom)).app W).toFunctor.obj x) ≫
        ((Aug U.obj.right).app W).toFunctor.map k := by
  let n := U.obj.right
  let l := pullback.fst (π.app n).hom U.obj.hom.hom
  let πproj := pullback.snd (π.app n).hom U.obj.hom.hom
  have hpb : l ≫ (π.app n).hom = πproj ≫ U.obj.hom.hom := pullback.condition
  let c : SpaceMap l ≫ SpaceMap (π.app n).hom ≅ SpaceMap πproj ≫ SpaceMap U.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp l (π.app n).hom).symm ≪≫
      eqToIso (congrArg (fun k => SpaceMap k) hpb) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp πproj U.obj.hom.hom
  refine ⟨(c.hom.as.app W).toNatTrans.app x, ?_⟩
  have hgen : ∀ (e : SpaceMap (π.app n).hom ≫ Aug n ≅ AugAm n ≫ h')
      (c₀ : SpaceMap l ≫ SpaceMap (π.app n).hom ≅ SpaceMap πproj ≫ SpaceMap U.obj.hom.hom),
      (((associator (SpaceMap l) (AugAm n) h' ≪≫
          whiskerLeftIso (SpaceMap l) e.symm ≪≫
          (associator (SpaceMap l) (SpaceMap (π.app n).hom) (Aug n)).symm ≪≫
          whiskerRightIso c₀ (Aug n) ≪≫
          associator (SpaceMap πproj) (SpaceMap U.obj.hom.hom) (Aug n)).hom.as.app W).toNatTrans.app x) =
        (e.inv.as.app W).toNatTrans.app (((SpaceMap l).app W).toFunctor.obj x) ≫
          ((Aug n).app W).toFunctor.map ((c₀.hom.as.app W).toNatTrans.app x) := by
    intro e c₀
    dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Iso.symm_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app,
      Cat.associator_hom_app, Cat.associator_hom_app]
    erw [eqToHom_refl, eqToHom_refl, eqToHom_refl,
      Category.comp_id, Category.id_comp, Category.id_comp]
  rw [relativeCechObjectAugmentationIso_ofModels_hom_app]
  exact hgen (θ n) c

set_option backward.isDefEq.respectTransparency false in
/-- The comparison also applies to arrows into a pullback chart with arbitrary source. -/
theorem relativeCechArbitraryChartLeftPaste_heq_ofModels
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅ AugAm n ≫ h')
    {B : SimplicialSpaceEtaleSite DM}
    {U₂ : SimplicialSpaceEtaleSite DA}
    (r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U₂)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((ofAlgSpace B.obj.left).toSchPseudofunctor).obj W) :
    HEq (((pasteLiftComparison((r.hom.left), (SquareProjection π U₂), (whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫ associator (SpaceMap (r.hom.left.hom)) (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U₂)) h'), (relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₂), (ObjectAug U₂))).hom.as.app W).toNatTrans.app x)
      (((pasteLiftComparison(((DM).map r.hom.right), ((π).app U₂.obj.right), (whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).symm h' ≪≫ associator (SpaceMap ((DM).map r.hom.right).hom) (AugAm U₂.obj.right) h'), ((θ U₂.obj.right).symm), (Aug U₂.obj.right))).hom.as.app W).toNatTrans.app (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj x)) := by
    obtain ⟨k₁, hk₁⟩ := relativeCechEtaleAugmentationNaturality_ofModels_app f' t' Am eAm
      r W x.down.as
    obtain ⟨l₁, hl₁⟩ := relativeCechObjectAugmentationIso_ofModels_app hS f hf a f' h' t' Am eAm π θ U₂ W
      (((SpaceMap (r.hom.left.hom)).app W).toFunctor.obj
        x)
    have hchartL := pasteLiftComparison_app
      (r.hom.left) (SquareProjection π U₂)
      (whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm
          r) h' ≪≫
        associator (SpaceMap (r.hom.left.hom))
          (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U₂)) h')
      (relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₂) W x
    have hdegL := pasteLiftComparison_app ((DM).map r.hom.right)
      ((π).app U₂.obj.right)
      (whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).symm h' ≪≫
        associator (SpaceMap ((DM).map r.hom.right).hom) (AugAm U₂.obj.right) h')
      ((θ U₂.obj.right).symm) W
      (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
        x)
    have he1 : (((whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm
            r) h' ≪≫
          associator (SpaceMap (r.hom.left.hom))
            (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U₂)) h').hom.as.app W).toNatTrans.app
          x) =
        (h'.app W).toFunctor.map
          (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm
            r).hom.as.app W).toNatTrans.app
            x) := by
      dsimp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom]
      erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app, eqToHom_refl,
        Category.comp_id]
    have he1deg : (((whiskerRightIso
            (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).symm h' ≪≫
          associator (SpaceMap ((DM).map r.hom.right).hom) (AugAm U₂.obj.right) h').hom.as.app W).toNatTrans.app
          (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
            x)) =
        (h'.app W).toFunctor.map
          (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).inv.as.app W).toNatTrans.app
            (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
              x)) := by
      dsimp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom]
      erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app, eqToHom_refl,
        Category.comp_id]
      dsimp only [Iso.symm_hom]
    have hchartLexp : (((pasteLiftComparison((r.hom.left), (SquareProjection π U₂), (whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫ associator (SpaceMap (r.hom.left.hom)) (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U₂)) h'), (relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₂), (ObjectAug U₂))).hom.as.app W).toNatTrans.app x) =
        (((h'.app W).toFunctor.map
            (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).inv.as.app W).toNatTrans.app
              (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
                x)) ≫
          (((AugAm U₂.obj.right ≫ h').app W).toFunctor.map k₁)) ≫
          ((((θ U₂.obj.right).inv.as.app W).toNatTrans.app
              (((SpaceMap (pullback.fst (π.app U₂.obj.right).hom U₂.obj.hom.hom)).app W).toFunctor.obj
                (((SpaceMap (r.hom.left.hom)).app W).toFunctor.obj
                  x))) ≫
            ((Aug U₂.obj.right).app W).toFunctor.map l₁)) := by
      refine hchartL.trans (congrArg₂ (· ≫ ·) ?_ hl₁)
      rw [he1]
      erw [hk₁, Functor.map_comp]
      rfl
    have hdegLexp : (((pasteLiftComparison(((DM).map r.hom.right), ((π).app U₂.obj.right), (whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).symm h' ≪≫ associator (SpaceMap ((DM).map r.hom.right).hom) (AugAm U₂.obj.right) h'), ((θ U₂.obj.right).symm), (Aug U₂.obj.right))).hom.as.app W).toNatTrans.app
          (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
            x)) =
        ((h'.app W).toFunctor.map
            (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).inv.as.app W).toNatTrans.app
              (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
                x)) ≫
          (((θ U₂.obj.right).inv.as.app W).toNatTrans.app
            (((SpaceMap ((DM).map r.hom.right).hom).app W).toFunctor.obj
              (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
                x)))) := by
      refine hdegL.trans (congrArg₂ (· ≫ ·) he1deg ?_)
      rfl
    let hβL : (((AugAm U₂.obj.right ≫ h').app W).toFunctor ⟶
          (((SpaceMap (π.app U₂.obj.right).hom).app W).toFunctor ⋙
            ((Aug U₂.obj.right).app W).toFunctor)) :=
      ((θ U₂.obj.right).inv.as.app W).toNatTrans
    let htL : ((((AugAm B.obj.right ≫ h').app W).toFunctor.obj
            (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
              x)) ⟶
          (((AugAm U₂.obj.right ≫ h').app W).toFunctor.obj
            (((SpaceMap ((DM).map r.hom.right).hom).app W).toFunctor.obj
              (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
                x)))) :=
      (h'.app W).toFunctor.map
        (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r.hom.right).inv.as.app W).toNatTrans.app
          (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
            x))
    let hkL : ((((SpaceMap ((DM).map r.hom.right).hom).app W).toFunctor.obj
            (((SpaceMap B.obj.hom.hom).app W).toFunctor.obj
              x)) ⟶
          (((SpaceMap (pullback.fst (π.app U₂.obj.right).hom U₂.obj.hom.hom)).app W).toFunctor.obj
            (((SpaceMap (r.hom.left.hom)).app W).toFunctor.obj
              x))) := k₁
    let hlL : ((((SpaceMap (π.app U₂.obj.right).hom).app W).toFunctor.obj
            (((SpaceMap (pullback.fst (π.app U₂.obj.right).hom U₂.obj.hom.hom)).app W).toFunctor.obj
              (((SpaceMap (r.hom.left.hom)).app W).toFunctor.obj
                x))) ⟶
          (((SpaceMap U₂.obj.hom.hom).app W).toFunctor.obj
            (((SpaceMap (pullback.snd (π.app U₂.obj.right).hom U₂.obj.hom.hom)).app W).toFunctor.obj
              (((SpaceMap (r.hom.left.hom)).app W).toFunctor.obj
                x)))) := l₁
    have hdiscL := relativeCechDiscretePaste_heq hβL htL hkL hlL
    exact HEq.trans (heq_of_eq hchartLexp)
      (HEq.trans hdiscL (heq_of_eq hdegLexp.symm))

set_option backward.isDefEq.respectTransparency false in
/-- Left route of the chart pasting: at a pullback-chart point, the left chart
paste's hom component is heterogeneously equal to the left degree paste's hom
component at the first pullback projection of the point. -/
theorem relativeCechChartLeftPaste_heq_ofModels
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅ AugAm n ≫ h')
    {U₁ U₂ : SimplicialSpaceEtaleSite DA} (s : U₁ ⟶ U₂)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((ofAlgSpace (SimplicialSpaceEtaleSite.pullbackObj π U₁).obj.left).toSchPseudofunctor).obj W) :
    HEq (((pasteLiftComparison((((SimplicialSpaceEtaleSite.pullbackFunctor π).map s).hom.left), (SquareProjection π U₂), (whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm ((SimplicialSpaceEtaleSite.pullbackFunctor π).map s)) h' ≪≫ associator (SpaceMap (((SimplicialSpaceEtaleSite.pullbackFunctor π).map s).hom.left.hom)) (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U₂)) h'), (relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₂), (ObjectAug U₂))).hom.as.app W).toNatTrans.app x)
      (((pasteLiftComparison(((DM).map s.hom.right), ((π).app U₂.obj.right), (whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm s.hom.right).symm h' ≪≫ associator (SpaceMap ((DM).map s.hom.right).hom) (AugAm U₂.obj.right) h'), ((θ U₂.obj.right).symm), (Aug U₂.obj.right))).hom.as.app W).toNatTrans.app (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj x)) := by
  exact relativeCechArbitraryChartLeftPaste_heq_ofModels hS f hf a f' h' t' Am eAm π θ
    ((SimplicialSpaceEtaleSite.pullbackFunctor π).map s) W x

set_option backward.isDefEq.respectTransparency false in
/-- Right route of the chart pasting: at a pullback-chart point, the right chart
paste's hom component is heterogeneously equal to the right degree paste's hom
component at the first pullback projection of the point. -/
theorem relativeCechChartRightPaste_heq_ofModels
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅ AugAm n ≫ h')
    {U₁ U₂ : SimplicialSpaceEtaleSite DA} (s : U₁ ⟶ U₂)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((ofAlgSpace (SimplicialSpaceEtaleSite.pullbackObj π U₁).obj.left).toSchPseudofunctor).obj W) :
    HEq (((pasteLiftComparison((SquareProjection π U₁), s.hom.left, (relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₁), (relativeCechEtaleAugmentationNaturality hS f hf a s), (ObjectAug U₂))).hom.as.app W).toNatTrans.app x)
      (((pasteLiftComparison(((π).app U₁.obj.right), ((DA).map s.hom.right), ((θ U₁.obj.right).symm), ((relativeCechSourceAugmentationNaturality hS f hf a s.hom.right).symm), (Aug U₂.obj.right))).hom.as.app W).toNatTrans.app (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj x)) := by
    obtain ⟨k₂, hk₂⟩ := relativeCechObjectAugmentationIso_ofModels_app hS f hf a f' h' t' Am eAm π θ U₁ W
      x
    obtain ⟨l₂, hl₂⟩ := relativeCechEtaleAugmentationNaturality_app hS f hf a s W
      ((((SpaceMap (SquareProjection π U₁).hom).app W).toFunctor.obj x).down.as)
    have hchartR := pasteLiftComparison_app (SquareProjection π U₁) s.hom.left
      (relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₁)
      (relativeCechEtaleAugmentationNaturality hS f hf a s) W x
    have hdegR := pasteLiftComparison_app ((π).app U₁.obj.right)
      ((DA).map s.hom.right) ((θ U₁.obj.right).symm)
      ((relativeCechSourceAugmentationNaturality hS f hf a s.hom.right).symm) W
      (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
        x)
    have hchartRexp : (((pasteLiftComparison((SquareProjection π U₁), s.hom.left, (relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₁), (relativeCechEtaleAugmentationNaturality hS f hf a s), (ObjectAug U₂))).hom.as.app W).toNatTrans.app x) =
        ((((θ U₁.obj.right).inv.as.app W).toNatTrans.app
            (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
              x)) ≫
          ((Aug U₁.obj.right).app W).toFunctor.map k₂) ≫
          ((((relativeCechSourceAugmentationNaturality hS f hf a s.hom.right).inv.as.app W).toNatTrans.app
              (((SpaceMap U₁.obj.hom.hom).app W).toFunctor.obj
                (((SpaceMap (SquareProjection π U₁).hom).app W).toFunctor.obj x))) ≫
            ((Aug U₂.obj.right).app W).toFunctor.map l₂) := by
      exact hchartR.trans (congrArg₂ (· ≫ ·) hk₂ hl₂)
    have hdegRexp : (((pasteLiftComparison(((π).app U₁.obj.right), ((DA).map s.hom.right), ((θ U₁.obj.right).symm), ((relativeCechSourceAugmentationNaturality hS f hf a s.hom.right).symm), (Aug U₂.obj.right))).hom.as.app W).toNatTrans.app
          (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
            x)) =
        (((θ U₁.obj.right).inv.as.app W).toNatTrans.app
            (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
              x)) ≫
          (((relativeCechSourceAugmentationNaturality hS f hf a s.hom.right).inv.as.app W).toNatTrans.app
            (((SpaceMap (π.app U₁.obj.right).hom).app W).toFunctor.obj
              (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
                x))) := by
      refine hdegR.trans (congrArg₂ (· ≫ ·) ?_ ?_) <;> rfl
    let hβR : (((Aug U₁.obj.right).app W).toFunctor ⟶
          (((SpaceMap ((DA).map s.hom.right).hom).app W).toFunctor ⋙
            ((Aug U₂.obj.right).app W).toFunctor)) :=
      ((relativeCechSourceAugmentationNaturality hS f hf a s.hom.right).inv.as.app W).toNatTrans
    let htR : ((((AugAm U₁.obj.right ≫ h').app W).toFunctor.obj
            (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
              x)) ⟶
          (((Aug U₁.obj.right).app W).toFunctor.obj
            (((SpaceMap (π.app U₁.obj.right).hom).app W).toFunctor.obj
              (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
                x)))) :=
      ((θ U₁.obj.right).inv.as.app W).toNatTrans.app
        (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj x)
    let hkR : ((((SpaceMap (π.app U₁.obj.right).hom).app W).toFunctor.obj
            (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
              x)) ⟶
          (((SpaceMap U₁.obj.hom.hom).app W).toFunctor.obj
            (((SpaceMap (pullback.snd (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
              x))) := k₂
    let hlR : ((((SpaceMap ((DA).map s.hom.right).hom).app W).toFunctor.obj
            (((SpaceMap U₁.obj.hom.hom).app W).toFunctor.obj
              (((SpaceMap (pullback.snd (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
                x))) ⟶
          (((SpaceMap U₂.obj.hom.hom).app W).toFunctor.obj
            (((SpaceMap s.hom.left.hom).app W).toFunctor.obj
              (((SpaceMap (pullback.snd (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
                x)))) := l₂
    have hdiscR := relativeCechDiscretePaste_heq hβR htR hkR hlR
    exact HEq.trans (heq_of_eq hchartRexp)
      (HEq.trans hdiscR (heq_of_eq hdegRexp.symm))

end ArbitrarySource

end HodgeAtoms.Stack

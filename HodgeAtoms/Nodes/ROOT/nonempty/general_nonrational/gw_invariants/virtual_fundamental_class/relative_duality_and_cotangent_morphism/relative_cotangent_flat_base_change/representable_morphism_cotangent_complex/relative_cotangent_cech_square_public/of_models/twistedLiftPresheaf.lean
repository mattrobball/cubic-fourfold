module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.chartPaste

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

section ArbitrarySource

variable {X X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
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
set_option quotPrecheck false in
local notation "ε" => relativeCotangentAugmentation hS f hf a hX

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

/-- At a test scheme and a point, the comparison cell of a twisted lift restricted
along `r` is the whiskered augmentation naturality of `r` followed by the comparison
cell of the original lift at the image point. -/
theorem twistedRestrictionApp_am : ∀ {W₁ W₂ : DMTotalSite} (r : W₁ ⟶ W₂) {V : Etale} (k : TwistedLiftAm f' h' t' Am eAm W₂ V)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W₁.obj.left).toSchPseudofunctor.obj T),
    (((restrictTwistedAm f' h' t' Am eAm r k).2.hom.as.app T).toNatTrans.app x) =
      (((whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫
        associator (SpaceMap r.hom.left.hom) (ObjectAugAm W₂) h').hom.as.app T).toNatTrans.app x) ≫
      ((k.2.hom.as.app T).toNatTrans.app (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x)) := by
  intro W₁ W₂ r V k T x
  exact pasteLiftComparison_app r.hom.left k.1
    (whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫
      associator (SpaceMap r.hom.left.hom) (ObjectAugAm W₂) h') k.2 T x

set_option backward.isDefEq.respectTransparency false in
theorem twistedAugmentationApp_am : ∀ {W₁ W₂ : DMTotalSite} (r : W₁ ⟶ W₂)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W₁.obj.left).toSchPseudofunctor.obj T),
    (((whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫
      associator (SpaceMap r.hom.left.hom) (ObjectAugAm W₂) h').hom.as.app T).toNatTrans.app x) =
      (h'.app T).toFunctor.map
        (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r).hom.as.app T).toNatTrans.app x) := by
  intro W₁ W₂ r T x
  dsimp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom]
  erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem twistedRestrictionComp_am : ∀ {W₁ W₂ W₃ : DMTotalSite} (r : W₁ ⟶ W₂) (s : W₂ ⟶ W₃) {V : Etale}
    (k : TwistedLiftAm f' h' t' Am eAm W₃ V),
    restrictTwistedAm f' h' t' Am eAm (r ≫ s) k = restrictTwistedAm f' h' t' Am eAm r (restrictTwistedAm f' h' t' Am eAm s k) := by
  intro W₁ W₂ W₃ r s V k
  refine relativeCechAugmentationSigma_ext (B₀ := fun φ : W₁.obj.left ⟶ V.V => SpaceMap φ.hom ≫ V.v) _ _ (Category.assoc r.hom.left s.hom.left k.1) ?_
  intro T x
  apply heq_of_eq
  erw [twistedRestrictionApp_am f' h' t' Am eAm (r ≫ s) k T x, twistedRestrictionApp_am f' h' t' Am eAm r (restrictTwistedAm f' h' t' Am eAm s k) T x,
    twistedRestrictionApp_am f' h' t' Am eAm s k T (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x),
    twistedAugmentationApp_am f' h' t' Am eAm (r ≫ s) T x, twistedAugmentationApp_am f' h' t' Am eAm r T x,
    twistedAugmentationApp_am f' h' t' Am eAm s T (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x),
    relativeCechEtaleAugmentationNaturality_ofModels_comp_app f' t' Am eAm r s T x,
    CategoryTheory.Functor.map_comp]
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem twistedRestrictionId_am : ∀ (W : DMTotalSite) {V : Etale} (k : TwistedLiftAm f' h' t' Am eAm W V),
    restrictTwistedAm f' h' t' Am eAm (𝟙 W) k = k := by
  intro W V k
  have h := (twistedRestrictionComp_am f' h' t' Am eAm (𝟙 W) (𝟙 W) k).symm.trans
    (congrArg (fun r : W ⟶ W => restrictTwistedAm f' h' t' Am eAm r k) (Category.id_comp _))
  refine relativeCechAugmentationSigma_ext (B₀ := fun φ : W.obj.left ⟶ V.V => SpaceMap φ.hom ≫ V.v)
    _ _ (Category.id_comp k.1) ?_
  intro T x
  apply heq_of_eq
  have he : ((restrictTwistedAm f' h' t' Am eAm (𝟙 W) (restrictTwistedAm f' h' t' Am eAm (𝟙 W) k)).2.hom.as.app T).toNatTrans.app x =
      ((restrictTwistedAm f' h' t' Am eAm (𝟙 W) k).2.hom.as.app T).toNatTrans.app x := by
    have hh := congrArg (fun t : TwistedLiftAm f' h' t' Am eAm W V =>
      @Sigma.mk (V.V.obj.obj T.as) (fun z => (h'.app T).toFunctor.obj ((ObjectAugAm W).app T |>.toFunctor.obj x) ⟶
        (V.v.app T).toFunctor.obj ⟨⟨z⟩⟩) (t.1.hom.app T.as x.down.as)
          ((t.2.hom.as.app T).toNatTrans.app x)) h
    exact eq_of_heq (Sigma.mk.inj hh).2
  let e₀ := whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (𝟙 W)) h' ≪≫
    associator (SpaceMap (InducedCategory.Hom.hom (𝟙 W)).left.hom) (ObjectAugAm W) h'
  refine (cancel_epi ((e₀.hom.as.app T).toNatTrans.app x)).1 ?_
  exact (twistedRestrictionApp_am f' h' t' Am eAm (𝟙 W) (restrictTwistedAm f' h' t' Am eAm (𝟙 W) k) T x).symm.trans
    (he.trans (twistedRestrictionApp_am f' h' t' Am eAm (𝟙 W) k T x))

end ArbitrarySource

end HodgeAtoms.Stack

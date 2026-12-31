module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.chartPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.degreePasting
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

set_option backward.isDefEq.respectTransparency false in
set_option quotPrecheck false in
local notation "DegreeAugmentationPastingAm(" π ", " θ ", " i ", " j ", " ρ ")" =>
  (let g := (DM).map (ρ)
   let k := (DA).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (relativeCechSourceAugmentation_ofModels f' t' Am eAm j) h'
   (⟨g ≫ (π).app j, pasteLiftComparison(g, (π).app j, e₁, ((θ) j).symm, (Aug j))⟩ :
      Σ φ : (DM).obj i ⟶ (DA).obj j,
        relativeCechSourceAugmentation_ofModels f' t' Am eAm i ≫ h' ≅ SpaceMap φ.hom ≫ Aug j) =
    ⟨(π).app i ≫ k, pasteLiftComparison((π).app i, k, ((θ) i).symm,
      (relativeCechSourceAugmentationNaturality hS f hf a (ρ)).symm, (Aug j))⟩)

private theorem relativeCechObjectAugmentationPasting_of_degreePasting_ofModels
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅ AugAm n ≫ h')
    {U₁ U₂ : SimplicialSpaceEtaleSite DA} (s : U₁ ⟶ U₂)
    (hn : DegreeAugmentationPastingAm(π, θ, U₁.obj.right, U₂.obj.right, s.hom.right)) :
    let U₁' := SimplicialSpaceEtaleSite.pullbackObj π U₁
    let U₂' := SimplicialSpaceEtaleSite.pullbackObj π U₂
    let s' := (SimplicialSpaceEtaleSite.pullbackFunctor π).map s
    let π₁ := SquareProjection π U₁
    let π₂ := SquareProjection π U₂
    let e₁ := whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm s') h' ≪≫
      associator (SpaceMap s'.hom.left.hom) (ObjectAugAm U₂') h'
    let e₂ := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₂
    let e₃ := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₁
    let e₄ := relativeCechEtaleAugmentationNaturality hS f hf a s
    (⟨s'.hom.left ≫ π₂, pasteLiftComparison(s'.hom.left, π₂, e₁, e₂, (ObjectAug U₂))⟩ :
      Σ φ : U₁'.obj.left ⟶ U₂.obj.left,
        ObjectAugAm U₁' ≫ h' ≅ SpaceMap φ.hom ≫ ObjectAug U₂) =
      ⟨π₁ ≫ s.hom.left, pasteLiftComparison(π₁, s.hom.left, e₃, e₄, (ObjectAug U₂))⟩ := by
  dsimp only
  refine relativeCechAugmentationSigma_ext
    (B₀ := fun φ : (SimplicialSpaceEtaleSite.pullbackObj π U₁).obj.left ⟶ U₂.obj.left =>
      SpaceMap φ.hom ≫ ObjectAug U₂) _ _ ?_ ?_
  · apply ObjectProperty.hom_ext
    exact SimplicialSpaceEtaleSite.pullbackFunctor_map_left_snd π s
  · intro W x
    obtain ⟨k₁, hk₁⟩ := relativeCechEtaleAugmentationNaturality_ofModels_app f' t' Am eAm
      ((SimplicialSpaceEtaleSite.pullbackFunctor π).map s) W x.down.as
    obtain ⟨l₁, hl₁⟩ := relativeCechObjectAugmentationIso_ofModels_app hS f hf a f' h' t' Am eAm π θ U₂ W
      (((SpaceMap (((SimplicialSpaceEtaleSite.pullbackFunctor π).map s).hom.left.hom)).app W).toFunctor.obj
        x)
    obtain ⟨k₂, hk₂⟩ := relativeCechObjectAugmentationIso_ofModels_app hS f hf a f' h' t' Am eAm π θ U₁ W
      x
    obtain ⟨l₂, hl₂⟩ := relativeCechEtaleAugmentationNaturality_app hS f hf a s W
      ((((SpaceMap (SquareProjection π U₁).hom).app W).toFunctor.obj x).down.as)
    have hmid_gen : ∀ L R : Σ φ : (DM).obj U₁.obj.right ⟶
          (DA).obj U₂.obj.right,
          AugAm U₁.obj.right ≫ h' ≅ SpaceMap φ.hom ≫ Aug U₂.obj.right,
        L = R →
        HEq ((L.2.hom.as.app W).toNatTrans.app
            (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
              x))
          ((R.2.hom.as.app W).toNatTrans.app
            (((SpaceMap (pullback.fst (π.app U₁.obj.right).hom U₁.obj.hom.hom)).app W).toFunctor.obj
              x)) := by
      rintro _ _ rfl
      exact HEq.rfl
    have hmid := hmid_gen _ _ hn
    exact HEq.trans (relativeCechChartLeftPaste_heq_ofModels hS f hf a f' h' t' Am eAm π θ s W x)
      (HEq.trans hmid
        (relativeCechChartRightPaste_heq_ofModels hS f hf a f' h' t' Am eAm π θ s W x).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The arbitrary-model augmentation comparison on pullback objects commutes
with a total-site arrow. Both paths are expressed over their common map to
the unprimed target chart. -/
private theorem relativeCechObjectAugmentationIso_naturality_ofModels
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (π : DM ⟶ DA)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (U₁ U₂ : TotalSite) (s : U₁ ⟶ U₂) :
    let U₁' := SimplicialSpaceEtaleSite.pullbackObj π U₁
    let U₂' := SimplicialSpaceEtaleSite.pullbackObj π U₂
    let s' := (SimplicialSpaceEtaleSite.pullbackFunctor π).map s
    let π₁ := SquareProjection π U₁
    let π₂ := SquareProjection π U₂
    let θ := relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
    let e₁ := whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm s') h' ≪≫
      associator (SpaceMap s'.hom.left.hom) (ObjectAugAm U₂') h'
    let e₂ := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₂
    let e₃ := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₁
    let e₄ := relativeCechEtaleAugmentationNaturality hS f hf a s
    (⟨s'.hom.left ≫ π₂, pasteLiftComparison(s'.hom.left, π₂, e₁, e₂, (relativeCechEtaleObjectAugmentation hS f hf a U₂))⟩ :
      Σ φ : U₁'.obj.left ⟶ U₂.obj.left,
        ObjectAugAm U₁' ≫ h' ≅ SpaceMap φ.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a U₂) =
      ⟨π₁ ≫ s.hom.left, pasteLiftComparison(π₁, s.hom.left, e₃, e₄, (relativeCechEtaleObjectAugmentation hS f hf a U₂))⟩ := by
  exact relativeCechObjectAugmentationPasting_of_degreePasting_ofModels hS f hf a f' h' t' Am eAm
    π (relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v) s
    (relativeCechSquareAugmentationIso_degreePasting_ofModels hS f f' hf h h' comm a t' Am eAm b e v s.hom.right)

set_option backward.isDefEq.respectTransparency false in
/-- The arbitrary-model pullback lift is natural in the unprimed total-site
object: restricting a lift along a site arrow and then forming the pullback
lift agrees with forming the pullback lift and then restricting along the
induced map of pullbacks. -/
theorem relativeCechSquarePullbackLift_restrict_ofModels
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (π : DM ⟶ DA)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (U₁ U₂ : TotalSite) (s : U₁ ⟶ U₂) (V : Etale)
    (k : relativeCechEtaleLift hS f hf a U₂ V) :
    @restrictTwistedAm X X' S' f' h' U' t' Am eAm _ (SimplicialSpaceEtaleSite.pullbackObj π U₂) ((SimplicialSpaceEtaleSite.pullbackFunctor π).map s) V
        (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U₂ V k) =
      relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U₁ V
        (relativeCechEtaleLift.restrict hS f hf a s
          (relativeCechEtaleAugmentationNaturality hS f hf a s) k) := by
  let s' := (SimplicialSpaceEtaleSite.pullbackFunctor π).map s
  let π₁ := SquareProjection π U₁
  let π₂ := SquareProjection π U₂
  let θ := relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
  let e₁ := whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm s') h' ≪≫
    associator (SpaceMap s'.hom.left.hom) (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U₂)) h'
  let e₂ := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₂
  let e₃ := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U₁
  let e₄ := relativeCechEtaleAugmentationNaturality hS f hf a s
  simp only [relativeCechSquarePullbackLift_ofModels_eq]
  exact etaleLiftComparison_postcompose s'.hom.left π₂ π₁ s.hom.left e₁ e₂ e₃ e₄
    (relativeCechObjectAugmentationIso_naturality_ofModels hS f hf a f' h h' comm t' Am eAm b e π v U₁ U₂ s) k.liftedMap k.comparison

end ArbitrarySource

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.liftPasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_equalizer_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

section ArbitrarySource

variable {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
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

set_option quotPrecheck false in
local notation "LocusAt(" V ", " k ", " l ", " T ", " x ")" =>
  (∃ h : (k).liftedMap.hom.app (T) (x) = (l).liftedMap.hom.app (T) (x),
    ((((k).comparison.symm ≪≫ (l).comparison).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      ((V).v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (X := T) h))

set_option backward.isDefEq.respectTransparency false in
/-- If two unprimed lifts have equal restricted pullback lifts along `r`, then at
every point of the source chart their lifted maps agree and their comparisons
match over the image point. -/
private theorem pullbackLiftLocus_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    {U : TotalSite} {V : Etale} {B : DMTotalSite} (r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
    (k l : relativeCechEtaleLift hS f hf a U V)
    (he : restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) =
      restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V l))
    (T : Scheme.{u}ᵒᵖ) (x : B.obj.left.obj.obj T) :
    LocusAt(V, k, l, T, (r.hom.left ≫ SquareProjection π U).hom.app T x) := by
  let πproj := SquareProjection π U
  let y := r.hom.left.hom.app T x
  let z := πproj.hom.app T y
  let θ := relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
  let E := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U
  let E₀ := whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫
    associator (SpaceMap r.hom.left.hom) (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U)) h'
  let d := ((E₀.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
    ((E.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩)
  let eval := fun t : TwistedLiftAm f' h' t' Am eAm B V =>
    @Sigma.mk (V.V.obj.obj T) (fun w => ((ObjectAugAm B ≫ h').app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶
      (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨w⟩⟩) (t.1.hom.app T x)
        ((t.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
  have formula (j : relativeCechEtaleLift hS f hf a U V) :
      eval (restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V j)) =
        ⟨j.liftedMap.hom.app T z, d ≫ (j.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩⟩ := by
    rw [relativeCechSquarePullbackLift_ofModels_eq]
    refine congrArg (Sigma.mk (j.liftedMap.hom.app T z)) ?_
    exact (pasteLiftComparison_app r.hom.left (πproj ≫ j.liftedMap) E₀
      (pasteLiftComparison(πproj, j.liftedMap, E, j.comparison, V.v)) ⟨T⟩ ⟨⟨x⟩⟩).trans
      ((congrArg (((E₀.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫ ·)
        (pasteLiftComparison_app πproj j.liftedMap E j.comparison ⟨T⟩ ⟨⟨y⟩⟩)).trans
        (Category.assoc _ _ _).symm)
  exact (liftLocusPoint V T (k.liftedMap.hom.app T z) (l.liftedMap.hom.app T z) d
    ((k.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    ((k.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    ((l.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    (congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩) k.comparison.inv_hom_id)).mpr
    (Sigma.mk.inj ((formula k).symm.trans ((congrArg eval he).trans (formula l))))

set_option backward.isDefEq.respectTransparency false in
/-- If two unprimed lifts have equal restricted pullback lifts along `r`, then
`r` factors through the pullback of a chart on which the two lifts agree. -/
theorem pullbackLiftEqualize_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    {U : TotalSite} {V : Etale} {B : DMTotalSite} (r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
    (k l : relativeCechEtaleLift hS f hf a U V)
    (he : restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) =
      restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V l)) :
    ∃ (U₀ : TotalSite) (j : U₀ ⟶ U) (r₀ : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U₀),
      r₀ ≫ (SimplicialSpaceEtaleSite.pullbackFunctor π).map j = r ∧
      relativeCechEtaleLift.restrict hS f hf a j (relativeCechEtaleAugmentationNaturality hS f hf a j) k =
      relativeCechEtaleLift.restrict hS f hf a j (relativeCechEtaleAugmentationNaturality hS f hf a j) l := by
  obtain ⟨Z, i, hi, hz, huniv⟩ := chartEqualizerLocus V k.liftedMap l.liftedMap
    (k.comparison.symm ≪≫ l.comparison)
  obtain ⟨g, hg, -⟩ := huniv (r.hom.left ≫ SquareProjection π U)
    (pullbackLiftLocus_ofModels hS f hf a f' h h' comm t' Am eAm b e v r k l he)
  let U₀ : TotalSite := ⟨⟨Z, U.obj.right, i ≫ U.obj.hom⟩,
    isEtaleSpaceHom_comp i U.obj.hom hi U.property⟩
  let j : U₀ ⟶ U := ObjectProperty.homMk
    { left := i, right := 𝟙 U.obj.right
      w := by
        rw [Functor.id_map, CategoryTheory.Functor.map_id, Category.comp_id] <;> rfl }
  let πapp := (π.app U.obj.right).hom
  let t := r.hom.left.hom ≫ pullback.fst πapp U.obj.hom.hom
  have hgi : g.hom ≫ i.hom = r.hom.left.hom ≫ pullback.snd πapp U.obj.hom.hom :=
    congrArg InducedCategory.Hom.hom hg
  have ht : t ≫ πapp = g.hom ≫ (i.hom ≫ U.obj.hom.hom) := by
    rw [← Category.assoc g.hom, hgi, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  let r₀ : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U₀ := ObjectProperty.homMk
    { left := ObjectProperty.homMk (pullback.lift t g.hom ht)
      right := r.hom.right
      w := by
        apply ObjectProperty.hom_ext
        exact (pullback.lift_fst t g.hom ht).trans (congrArg InducedCategory.Hom.hom r.hom.w) }
  refine ⟨U₀, j, r₀, ?_, liftLocusRestrict hS f hf a j k l hz⟩
  let u := SimplicialSpaceEtaleSite.pullbackFunctor π
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    change r₀.hom.left.hom ≫ (u.map j).hom.left.hom = r.hom.left.hom
    apply pullback.hom_ext
    · have hj : (u.map j).hom.left.hom ≫ pullback.fst πapp U.obj.hom.hom =
          pullback.fst πapp U₀.obj.hom.hom := by
        have hw : (u.map j).hom.left ≫ (SimplicialSpaceEtaleSite.pullbackObj π U).obj.hom =
            (SimplicialSpaceEtaleSite.pullbackObj π U₀).obj.hom ≫ (DM).map (𝟙 U.obj.right) := (u.map j).hom.w
        have hmap := (DM).map_id U.obj.right
        exact congrArg InducedCategory.Hom.hom (hw.trans
          ((congrArg ((SimplicialSpaceEtaleSite.pullbackObj π U₀).obj.hom ≫ ·) hmap).trans (Category.comp_id _)))
      rw [Category.assoc, hj]
      exact pullback.lift_fst t g.hom ht
    · rw [Category.assoc, SimplicialSpaceEtaleSite.pullbackFunctor_map_left_snd π j,
        ← Category.assoc]
      exact (congrArg (· ≫ i.hom) (pullback.lift_snd t g.hom ht)).trans hgi
  · exact Category.comp_id r.hom.right

end ArbitrarySource

end HodgeAtoms.Stack

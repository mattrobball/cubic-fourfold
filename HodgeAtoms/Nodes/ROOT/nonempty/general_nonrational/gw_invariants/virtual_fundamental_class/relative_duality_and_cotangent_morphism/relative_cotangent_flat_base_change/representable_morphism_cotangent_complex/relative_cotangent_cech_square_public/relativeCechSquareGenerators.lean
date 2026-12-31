module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import StacksFrontier.CategoryTheory.Sites.JointlyLocallySurjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sheafPullbackTransposeIsIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_equalizer_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLocalFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareAtlasTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_section_pair_fibre_chart

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLiftPasting

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI
section Square

variable {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (b : a'.U ⟶ a.U)
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "F" => (relativeCechDiagramMap f a.map
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.2))
set_option quotPrecheck false in
local notation "F'" => (relativeCechDiagramMap f' a'.map
  (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)
  (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).2.2))
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "ε'" => relativeCotangentAugmentation hS' f' hf' a' hX'
local notation "η" => inducedEtaleRingedToposMorphism h' hX hX'

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
local notation "Aug'" => relativeCechSourceAugmentation hS' f' hf' a'
local notation "ObjectAug" => relativeCechEtaleObjectAugmentation hS f hf a
local notation "ObjectAug'" => relativeCechEtaleObjectAugmentation hS' f' hf' a'

local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "J'" => etaleTopology X'.toSchPseudofunctor
local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Etale'" => AlgebraicSpaceEtaleObject X'.toSchPseudofunctor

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

section AugmentationComparison

set_option quotPrecheck false in
local notation "UnprimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)

set_option quotPrecheck false in
local notation "PrimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)

set_option quotPrecheck false in
local notation "DegreeAugmentationPasting(" p ", " θ ", " i ", " j ", " ρ ")" =>
  (let g := (PrimedDiagram).map (ρ)
   let k := (UnprimedDiagram).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality hS' f' hf' a' (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (Aug' j) h'
   (⟨g ≫ (p).app j, pasteLiftComparison(g, (p).app j, e₁, ((θ) j).symm, (Aug j))⟩ :
      Σ φ : (PrimedDiagram).obj i ⟶ (UnprimedDiagram).obj j,
        Aug' i ≫ h' ≅ SpaceMap φ.hom ≫ Aug j) =
    ⟨(p).app i ≫ k, pasteLiftComparison((p).app i, k, ((θ) i).symm,
      (relativeCechSourceAugmentationNaturality hS f hf a (ρ)).symm, (Aug j))⟩)

set_option quotPrecheck false in
local notation "TotalSite" => SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))

set_option quotPrecheck false in
local notation "PrimedTotalSite" => SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2))

set_option quotPrecheck false in
local notation "PrimedTotalTopology" => SimplicialSpaceEtaleSite.topology
  (strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2))

set_option quotPrecheck false in
local notation "EtaleYoneda" => yoneda ⋙ presheafToSheaf J (Type _)
set_option quotPrecheck false in
local notation "UnprimedLifts" => EtaleYoneda ⋙ (ε).geometric.L
set_option quotPrecheck false in
local notation "PrimedInverseImage" => EtaleYoneda ⋙ ((η).comp (ε')).geometric.L

set_option quotPrecheck false in
local notation "TwistedLift" W:arg target:arg =>
  (Σ φ : (W).obj.left ⟶ (target).V, ObjectAug' (W) ≫ h' ≅ SpaceMap φ.hom ≫ (target).v)

set_option quotPrecheck false in
local notation "restrictTwisted" r:arg W:arg k:arg =>
  relativeCechEtaleLiftRestrict hS' f' hf' a' (r)
    (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (r)) h' ≪≫
      associator (SpaceMap (InducedCategory.Hom.hom (r)).left.hom) (ObjectAug' (W)) h') (k)

set_option quotPrecheck false in
local notation "TwistedSections" T:arg =>
  (∀ (V : Etale) (W : PrimedTotalSite), (((T).obj V).obj.obj (op W)) ≃ TwistedLift W V)

set_option quotPrecheck false in
local notation "TwistedRestriction" T:arg i:arg =>
  (∀ (V : Etale) {W₁ W₂ : PrimedTotalSite} (r : W₁ ⟶ W₂)
    (x : ((T).obj V).obj.obj (op W₂)),
    (i) V W₁ (((T).obj V).obj.map r.op x) = restrictTwisted r W₂ ((i) V W₂ x))

set_option quotPrecheck false in
local notation "TwistedPostcomposition" T:arg i:arg =>
  (∀ {V₁ V₂ : Etale} (k : V₁ ⟶ V₂) (W : PrimedTotalSite)
    (x : ((T).obj V₁).obj.obj (op W)),
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((PrimedDiagram).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (Aug' n) h'
    let y := (i) V₁ W x
    let z := (sectionPairPostcomposition (Aug' n ≫ h') k hX
      (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩
    (i) V₂ W (((T).map k).hom.app (op W) x) = ⟨z.1, c ≪≫ z.2.symm⟩)

set_option quotPrecheck false in
local notation "LeftUnitAgrees(" p ", " v ", " i ", " ν ")" =>
  (∀ (V : Etale) (U : TotalSite) (k : relativeCechEtaleLift hS f hf a U V),
      (i) V (SimplicialSpaceEtaleSite.pullbackObj (p) U)
        (((ν).app V).hom.app (op U)
          ((relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k)) =
        relativeCechSquarePullbackLift hS hS' f f' hf hf' h h' comm a a' b e (v) U V k)

set_option quotPrecheck false in
local notation "RightMapAgrees(" i ", " μ ")" =>
  (∀ (V : Etale) (V' : Etale') (W : PrimedTotalSite)
    (k' : relativeCechEtaleLift hS' f' hf' a' W V')
    (l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op V')),
    let s := ((sheafificationAdjunction J' (Type _)).homEquiv
      (yoneda.obj V') ((sectionPairFunctor h' hX hX').obj V)).symm (yonedaEquiv.symm l)
    (i) V W (((μ).app V).hom.app (op W)
      (((ε').geometric.L.map (s ≫ sectionPairsToEtaleInverseImage hX hX' h' V)).hom.app
        (op W) ((relativeCechLiftIdentification hS' f' hf' a' hX' V').inv.app (op W) k'))) =
      relativeCechSquareComposeLift hX hX' hS' f' hf' h' a' W V V' k' l)

section
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators.0.HodgeAtoms.Stack.liftLocusPoint"]
theorem liftLocusPoint (V : Etale) (T : Scheme.{u}ᵒᵖ)
    (y z : V.V.obj.obj T) {c d : X.toSchPseudofunctor.obj ⟨T⟩}
    (p : d ⟶ c)
    (a : c ⟶ (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)
    (a' : (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩ ⟶ c)
    (b : c ⟶ (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨z⟩⟩)
    (ha : a' ≫ a = 𝟙 _) :
    (∃ h : y = z, a' ≫ b =
      (V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := V.V.obj) (X := T) (M := ⟨⟨y⟩⟩) (N := ⟨⟨z⟩⟩) h)) ↔
    y = z ∧ HEq (p ≫ a) (p ≫ b) := by
  constructor
  · rintro ⟨rfl, hab⟩
    have hid (g : (⟨⟨y⟩⟩ : (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨T⟩) ⟶ ⟨⟨y⟩⟩) :
        (V.v.app ⟨T⟩).toFunctor.map g = 𝟙 _ := by
      rw [show g = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    rw [hid] at hab
    rw [(cancel_epi a').mp (ha.trans hab.symm)]
    exact ⟨rfl, HEq.rfl⟩
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [← (cancel_epi p).mp (eq_of_heq h), ha]
    have hid (g : (⟨⟨y⟩⟩ : (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨T⟩) ⟶ ⟨⟨y⟩⟩) :
        (V.v.app ⟨T⟩).toFunctor.map g = 𝟙 _ := by
      rw [show g = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    exact (hid _).symm

end

set_option quotPrecheck false in
local notation "LocusAt(" V ", " k ", " l ", " T ", " x ")" =>
  (∃ h : (k).liftedMap.hom.app (T) (x) = (l).liftedMap.hom.app (T) (x),
    ((((k).comparison.symm ≪≫ (l).comparison).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      ((V).v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (X := T) h))

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators.0.HodgeAtoms.Stack.liftLocusRestrict"]
theorem liftLocusRestrict {U U₀ : TotalSite} {V : Etale} (r : U₀ ⟶ U)
    (k l : relativeCechEtaleLift hS f hf a U V)
    (hl : ∀ (T : Scheme.{u}ᵒᵖ) (z : U₀.obj.left.obj.obj T),
      LocusAt(V, k, l, T, r.hom.left.hom.app T z)) :
    relativeCechEtaleLift.restrict hS f hf a r (relativeCechEtaleAugmentationNaturality hS f hf a r) k =
    relativeCechEtaleLift.restrict hS f hf a r (relativeCechEtaleAugmentationNaturality hS f hf a r) l := by
  let E := relativeCechEtaleAugmentationNaturality hS f hf a r
  let mk := fun t : Σ φ : U₀.obj.left ⟶ V.V, ObjectAug U₀ ≅ SpaceMap φ.hom ≫ V.v =>
    (⟨t.1, t.2⟩ : relativeCechEtaleLift hS f hf a U₀ V)
  have hmap : r.hom.left ≫ k.liftedMap = r.hom.left ≫ l.liftedMap := by
    apply ObjectProperty.hom_ext
    ext T x
    exact (hl T x).choose
  refine congrArg mk (relativeCechAugmentationSigma_ext
    (B₀ := fun φ : U₀.obj.left ⟶ V.V => SpaceMap φ.hom ≫ V.v)
    (relativeCechEtaleLift.restrict hS f hf a r E k).comparison
    (relativeCechEtaleLift.restrict hS f hf a r E l).comparison hmap ?_)
  rintro ⟨T⟩ ⟨⟨x⟩⟩
  let z := r.hom.left.hom.app T x
  have he := (liftLocusPoint V T (k.liftedMap.hom.app T z) (l.liftedMap.hom.app T z)
    ((E.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
    ((k.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    ((k.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    ((l.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    (congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩) k.comparison.inv_hom_id)).mp
      (hl T x)
  exact (heq_of_eq (relativeCechEtaleLiftRestrict_app hS f hf a r E k ⟨T⟩ x)).trans
    (he.2.trans (heq_of_eq (relativeCechEtaleLiftRestrict_app hS f hf a r E l ⟨T⟩ x)).symm)

set_option quotPrecheck false in
local notation "SquareLift(" v ", " U ", " V ", " k ")" =>
  (relativeCechSquarePullbackLift hS hS' f f' hf hf' h h' comm a a' b e (v) (U) (V) (k))
set_option quotPrecheck false in
local notation "PB" p:arg U:arg => SimplicialSpaceEtaleSite.pullbackObj (p) (U)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackLiftLocus {p : _} {q : _}
    (v : relativeCechSquareHasPoints hS hS' f f' hf hf' h h' comm a a' b e p q)
    {U : TotalSite} {V : Etale} {B : PrimedTotalSite} (r : B ⟶ PB p U)
    (k l : relativeCechEtaleLift hS f hf a U V)
    (he : restrictTwisted r (PB p U) SquareLift(v, U, V, k) =
      restrictTwisted r (PB p U) SquareLift(v, U, V, l))
    (T : Scheme.{u}ᵒᵖ) (x : B.obj.left.obj.obj T) :
    LocusAt(V, k, l, T, (r.hom.left ≫ SquareProjection p U).hom.app T x) := by
  let π := SquareProjection p U
  let y := r.hom.left.hom.app T x
  let z := π.hom.app T y
  let θ := relativeCechSquareAugmentationIso hS hS' f f' hf hf' h h' comm a a' b e
    (fun n W => ((relativeCechSquareHasPoints_iff.mp v) n W).1)
  let E := relativeCechObjectAugmentationIso hS hS' f f' hf hf' h' a a' p θ U
  let E₀ := whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' r) h' ≪≫
    associator (SpaceMap r.hom.left.hom) (ObjectAug' (PB p U)) h'
  let d := ((E₀.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
    ((E.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩)
  let eval := fun t : TwistedLift B V =>
    @Sigma.mk (V.V.obj.obj T) (fun w => ((ObjectAug' B ≫ h').app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶
      (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨w⟩⟩) (t.1.hom.app T x)
        ((t.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
  have formula (j : relativeCechEtaleLift hS f hf a U V) :
      eval (restrictTwisted r (PB p U) SquareLift(v, U, V, j)) =
        ⟨j.liftedMap.hom.app T z, d ≫ (j.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩⟩ := by
    rw [relativeCechSquarePullbackLift_eq]
    refine congrArg (Sigma.mk (j.liftedMap.hom.app T z)) ?_
    exact (pasteLiftComparison_app r.hom.left (π ≫ j.liftedMap) E₀
      (pasteLiftComparison(π, j.liftedMap, E, j.comparison, V.v)) ⟨T⟩ ⟨⟨x⟩⟩).trans
      ((congrArg (((E₀.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫ ·)
        (pasteLiftComparison_app π j.liftedMap E j.comparison ⟨T⟩ ⟨⟨y⟩⟩)).trans
        (Category.assoc _ _ _).symm)
  exact (liftLocusPoint V T (k.liftedMap.hom.app T z) (l.liftedMap.hom.app T z) d
    ((k.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    ((k.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    ((l.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
    (congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩) k.comparison.inv_hom_id)).mpr
    (Sigma.mk.inj ((formula k).symm.trans ((congrArg eval he).trans (formula l))))

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackLiftEqualize {p : _} {q : _}
    (v : relativeCechSquareHasPoints hS hS' f f' hf hf' h h' comm a a' b e p q)
    {U : TotalSite} {V : Etale} {B : PrimedTotalSite} (r : B ⟶ PB p U)
    (k l : relativeCechEtaleLift hS f hf a U V)
    (he : restrictTwisted r (PB p U) SquareLift(v, U, V, k) =
      restrictTwisted r (PB p U) SquareLift(v, U, V, l)) :
    ∃ (U₀ : TotalSite) (j : U₀ ⟶ U) (r₀ : B ⟶ PB p U₀),
      r₀ ≫ (SimplicialSpaceEtaleSite.pullbackFunctor p).map j = r ∧
      relativeCechEtaleLift.restrict hS f hf a j (relativeCechEtaleAugmentationNaturality hS f hf a j) k =
      relativeCechEtaleLift.restrict hS f hf a j (relativeCechEtaleAugmentationNaturality hS f hf a j) l := by
  obtain ⟨Z, i, hi, hz, huniv⟩ := chartEqualizerLocus V k.liftedMap l.liftedMap
    (k.comparison.symm ≪≫ l.comparison)
  obtain ⟨g, hg, -⟩ := huniv (r.hom.left ≫ SquareProjection p U)
    (pullbackLiftLocus hS hS' f f' hf hf' h h' comm a a' b e v r k l he)
  let U₀ : TotalSite := ⟨⟨Z, U.obj.right, i ≫ U.obj.hom⟩,
    isEtaleSpaceHom_comp i U.obj.hom hi U.property⟩
  let j : U₀ ⟶ U := ObjectProperty.homMk
    { left := i, right := 𝟙 U.obj.right
      w := by
        rw [Functor.id_map, CategoryTheory.Functor.map_id, Category.comp_id] <;> rfl }
  let π := (p.app U.obj.right).hom
  let t := r.hom.left.hom ≫ pullback.fst π U.obj.hom.hom
  have hgi : g.hom ≫ i.hom = r.hom.left.hom ≫ pullback.snd π U.obj.hom.hom :=
    congrArg InducedCategory.Hom.hom hg
  have ht : t ≫ π = g.hom ≫ (i.hom ≫ U.obj.hom.hom) := by
    rw [← Category.assoc g.hom, hgi, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  let r₀ : B ⟶ PB p U₀ := ObjectProperty.homMk
    { left := ObjectProperty.homMk (pullback.lift t g.hom ht)
      right := r.hom.right
      w := by
        apply ObjectProperty.hom_ext
        exact (pullback.lift_fst t g.hom ht).trans (congrArg InducedCategory.Hom.hom r.hom.w) }
  refine ⟨U₀, j, r₀, ?_, liftLocusRestrict hS f hf a j k l hz⟩
  let u := SimplicialSpaceEtaleSite.pullbackFunctor p
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    change r₀.hom.left.hom ≫ (u.map j).hom.left.hom = r.hom.left.hom
    apply pullback.hom_ext
    · have hj : (u.map j).hom.left.hom ≫ pullback.fst π U.obj.hom.hom =
          pullback.fst π U₀.obj.hom.hom := by
        have hw : (u.map j).hom.left ≫ (PB p U).obj.hom =
            (PB p U₀).obj.hom ≫ (PrimedDiagram).map (𝟙 U.obj.right) := (u.map j).hom.w
        have hmap := (PrimedDiagram).map_id U.obj.right
        exact congrArg InducedCategory.Hom.hom (hw.trans
          ((congrArg ((PB p U₀).obj.hom ≫ ·) hmap).trans (Category.comp_id _)))
      rw [Category.assoc, hj]
      exact pullback.lift_fst t g.hom ht
    · rw [Category.assoc, SimplicialSpaceEtaleSite.pullbackFunctor_map_left_snd p j,
        ← Category.assoc]
      exact (congrArg (· ≫ i.hom) (pullback.lift_snd t g.hom ht)).trans hgi
  · exact Category.comp_id r.hom.right

set_option quotPrecheck false in
local notation "Standard(" D ", " W ")" =>
  (show AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj (W).obj.right)).toSchPseudofunctor from
    ⟨(W).obj.left, SpaceMap (W).obj.hom.hom, (isEtaleSpaceHom_iff _).1 (W).property⟩)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators.0.HodgeAtoms.Stack.flippedComposite"]
theorem flippedComposite {Y Z : StackInGroupoids.{u}}
    (F₀ : StackInGroupoids.Hom Y X) (G₀ : StackInGroupoids.Hom Z Y)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Etale) (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf F₀ V hX hY).obj (op U))
    (t : (sectionPairPresheaf G₀ U hY hZ).obj (op W))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T) :
    let z := etaleCompositeSectionPair F₀ G₀ hX hY hZ V U W s t
    (z.2.inv.as.app T).toNatTrans.app x =
      (F₀.app T).toFunctor.map ((t.2.inv.as.app T).toNatTrans.app x) ≫
        (s.2.inv.as.app T).toNatTrans.app (((SpaceMap t.1.hom).app T).toFunctor.obj x) := by
  intro z
  let y := ((SpaceMap t.1.hom).app T).toFunctor.obj x
  have hi : (z.2.inv.as.app T).toNatTrans.app x =
      (F₀.app T).toFunctor.map ((t.2.inv.as.app T).toNatTrans.app x) ≫
        (s.2.inv.as.app T).toNatTrans.app y := by
    apply (cancel_mono ((z.2.hom.as.app T).toNatTrans.app x)).mp
    have hz : (z.2.inv.as.app T).toNatTrans.app x ≫ (z.2.hom.as.app T).toNatTrans.app x = 𝟙 _ :=
      congrArg (fun m => (m.as.app T).toNatTrans.app x) z.2.inv_hom_id
    have hs : (s.2.inv.as.app T).toNatTrans.app y ≫ (s.2.hom.as.app T).toNatTrans.app y = 𝟙 _ :=
      congrArg (fun m => (m.as.app T).toNatTrans.app y) s.2.inv_hom_id
    have ht : (t.2.inv.as.app T).toNatTrans.app x ≫ (t.2.hom.as.app T).toNatTrans.app x = 𝟙 _ :=
      congrArg (fun m => (m.as.app T).toNatTrans.app x) t.2.inv_hom_id
    rw [hz]
    erw [etaleCompositeSectionPair_snd_app F₀ G₀ hX hY hZ V U W s t T x,
      Category.assoc, ← Category.assoc ((s.2.inv.as.app T).toNatTrans.app y), hs,
      Category.id_comp, ← Functor.map_comp, ht, CategoryTheory.Functor.map_id]
    rfl
  exact hi

set_option quotPrecheck false in
local notation "DegreeCell(" p ", " θ ", " m ", " ρ ")" =>
  (let g := (PrimedDiagram).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality hS' f' hf' a' (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (Aug' (m)) h'
   pasteLiftComparison(g, (p).app (m), e₁, ((θ) (m)).symm, (Aug (m))))

set_option quotPrecheck false in
local notation "ChartCell(" B ", " c ", " g ", " m ")" =>
  (associator (SpaceMap (B).obj.hom.hom) (Aug' (B).obj.right) h' ≪≫
    whiskerLeftIso (SpaceMap (B).obj.hom.hom) (c) ≪≫
    (associator (SpaceMap (B).obj.hom.hom) (SpaceMap (g).hom) (Aug (m))).symm)

set_option quotPrecheck false in
local notation "TwCell(" r ", " W ")" =>
  (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (r)) h' ≪≫
    associator (SpaceMap (r).hom.left.hom) (ObjectAug' (W)) h')

set_option backward.isDefEq.respectTransparency false in
private theorem sectionPairTwistedEquiv {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (F₀ : StackInGroupoids.Hom Z X) (V : Etale)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    {α : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (C : α ≅ W.v ≫ F₀) :
    ∃ e : (Σ φ : W.V ⟶ V.V, α ≅ SpaceMap φ.hom ≫ V.v) ≃
        (sectionPairPresheaf F₀ V hX hZ).obj (op W),
      (∀ y, e y = ⟨y.1, y.2.symm ≪≫ C⟩) ∧
      ∀ (y : Σ φ : W.V ⟶ V.V, α ≅ SpaceMap φ.hom ≫ V.v)
        (z : (sectionPairPresheaf F₀ V hX hZ).obj (op W)), y.1 = z.1 →
        (∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
         HEq ((y.2.hom.as.app T).toNatTrans.app x)
           ((C.hom.as.app T).toNatTrans.app x ≫ (z.2.inv.as.app T).toNatTrans.app x)) →
        e y = z := by
  let e : (Σ φ : W.V ⟶ V.V, α ≅ SpaceMap φ.hom ≫ V.v) ≃
      (sectionPairPresheaf F₀ V hX hZ).obj (op W) :=
    { toFun := fun y => ⟨y.1, y.2.symm ≪≫ C⟩
      invFun := fun z => ⟨z.1, C ≪≫ z.2.symm⟩
      left_inv := by
        rintro ⟨φ, η₀⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        simp
      right_inv := by
        rintro ⟨φ, η₀⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        simp }
  refine ⟨e, fun _ => rfl, ?_⟩
  intro y z hφ he
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  exact relativeCechAugmentationSigma_ext (B₀ := fun φ : W.V ⟶ V.V => SpaceMap φ.hom ≫ V.v)
    y.2 (C ≪≫ z.2.symm) hφ he

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators.0.HodgeAtoms.Stack.pairPasting"]
theorem pairPasting {Y Z : StackInGroupoids.{u}}
    (f₀ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Etale) (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    {α : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (d : α ≅ (W.v ≫ g) ≫ f₀) :
    ∃ flip : (Σ φ : W.V ⟶ V.V, α ≅ SpaceMap φ.hom ≫ V.v) ≃
        (sectionPairPresheaf (g.vcomp f₀) V hX hZ).obj (op W),
      ∀ (s : (sectionPairPresheaf f₀ V hX hY).obj (op U))
        (t : (sectionPairPresheaf g U hY hZ).obj (op W)),
        let τ : W.v ≫ g ≅ SpaceMap t.1.hom ≫ U.v := t.2.symm
        let E₁ := d ≪≫ whiskerRightIso τ f₀ ≪≫ associator (SpaceMap t.1.hom) U.v f₀
        let E₂ : U.v ≫ f₀ ≅ SpaceMap s.1.hom ≫ V.v := s.2.symm
        flip ⟨t.1 ≫ s.1, pasteLiftComparison(t.1, s.1, E₁, E₂, V.v)⟩ =
          etaleCompositeSectionPair f₀ g hX hY hZ V U W s t := by
  let C₀ : (W.v ≫ g) ≫ f₀ ≅ W.v ≫ (g ≫ f₀) :=
    Pseudofunctor.StrongTrans.associator W.v g f₀
  let C := d ≪≫ C₀
  obtain ⟨flip, -, he⟩ := sectionPairTwistedEquiv hX hZ (g.vcomp f₀) V W C
  refine ⟨flip, ?_⟩
  intro s t τ E₁ E₂
  let z := etaleCompositeSectionPair f₀ g hX hY hZ V U W s t
  refine he _ z (show t.1 ≫ s.1 = z.1 from rfl) ?_
  intro T x
  apply heq_of_eq
  refine (pasteLiftComparison_app t.1 s.1 E₁ E₂ T x).trans ?_
  have hE₁ : (E₁.hom.as.app T).toNatTrans.app x =
      (d.hom.as.app T).toNatTrans.app x ≫
        (f₀.app T).toFunctor.map ((t.2.inv.as.app T).toNatTrans.app x) := by
    dsimp only [E₁, Iso.trans_hom, Bicategory.whiskerRightIso_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app]
    simp
    rfl
  have hC : (C.hom.as.app T).toNatTrans.app x = (d.hom.as.app T).toNatTrans.app x := by
    dsimp only [C, C₀, Iso.trans_hom]
    erw [Cat.Hom₂.comp_app, Cat.associator_hom_app]
    simp
  change _ = (C.hom.as.app T).toNatTrans.app x ≫ (z.2.inv.as.app T).toNatTrans.app x
  rw [hE₁, hC, Category.assoc]
  exact congrArg ((d.hom.as.app T).toNatTrans.app x ≫ ·)
    (flippedComposite hX f₀ g hY hZ V U W s t T x).symm

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators.0.HodgeAtoms.Stack.standardFibrePair"]
theorem standardFibrePair {Y Z : StackInGroupoids.{u}}
    (f₀ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Etale) (U' U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (eU : U' ≅ U)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s' : (sectionPairPresheaf f₀ V hX hY).obj (op U'))
    (hs : ∀ y : (sectionPairPresheaf (g.vcomp f₀) V hX hZ).obj (op W),
      ∃ t' : (sectionPairPresheaf g U' hY hZ).obj (op W),
        etaleCompositeSectionPair f₀ g hX hY hZ V U' W s' t' = y)
    (y : (sectionPairPresheaf (g.vcomp f₀) V hX hZ).obj (op W)) :
    ∃ (s : (sectionPairPresheaf f₀ V hX hY).obj (op U))
      (t : (sectionPairPresheaf g U hY hZ).obj (op W)),
      etaleCompositeSectionPair f₀ g hX hY hZ V U W s t = y := by
  obtain ⟨t', ht⟩ := hs y
  let s := (sectionPairPresheaf f₀ V hX hY).map eU.inv.op s'
  let P := sectionPairFunctor g hY hZ
  let t := (P.map eU.hom).hom.app (op W) t'
  refine ⟨s, t, ?_⟩
  refine ((etaleCompositeSectionPairNaturality f₀ g hX hY hZ V).2
    eU.inv.op s' W t).trans ?_
  have ht' : (P.map eU.inv).hom.app (op W) t = t' :=
    ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (P.mapIso eU).hom_inv_id) (op W)) t'
  exact (congrArg (etaleCompositeSectionPair f₀ g hX hY hZ V U' W s') ht').trans ht

set_option backward.isDefEq.respectTransparency false in
include hX in
theorem relativeCechSquareAtlasGeneration {p : _} {q : _}
    (v : relativeCechSquareHasPoints hS hS' f f' hf hf' h h' comm a a' b e p q)
    (V : Etale) (B : PrimedTotalSite) (m : SemiSimplexCategoryᵒᵖ) (ρ : B.obj.right ⟶ m)
    (A : Scheme.{u}) (aat : yoneda.obj A ⟶ ((UnprimedDiagram).obj m).obj)
    (ha : EtaleAtlas aat) (j : B.obj.left ⟶ AlgSpace.ofScheme.obj A)
    (hj : j.hom ≫ aat = B.obj.hom.hom ≫ ((PrimedDiagram).map ρ ≫ p.app m).hom)
    (x : TwistedLift B V) :
    ∃ (U : TotalSite) (k : relativeCechEtaleLift hS f hf a U V) (r : B ⟶ PB p U),
      restrictTwisted r (PB p U) SquareLift(v, U, V, k) = x := by
  let Y := (UnprimedDiagram).obj m
  let Z := (PrimedDiagram).obj B.obj.right
  let hZ := algebraicSpace_isDeligneMumford Z
  let W := Standard(PrimedDiagram, B)
  let θ := relativeCechSquareAugmentationIso hS hS' f f' hf hf' h h' comm a a' b e
    (fun n W => ((relativeCechSquareHasPoints_iff.mp v) n W).1)
  let g := (PrimedDiagram).map ρ ≫ p.app m
  let c := DegreeCell(p, θ, m, ρ)
  let d := ChartCell(B, c, g, m)
  let hY := algebraicSpace_isDeligneMumford Y
  let π : AlgSpace.ofScheme.obj A ⟶ Y := ObjectProperty.homMk aat
  have hπ := (isEtaleSpaceHom_iff π).mp (isEtaleSpaceHom_of_etaleAtlas π ha)
  let G₀ : (ofAlgSpace Z).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor := SpaceMap g.hom
  obtain ⟨U', s', hs⟩ := etaleSectionPair_fibreChart (Y := ofAlgSpace Y) (Z := ofAlgSpace Z)
    (Aug m) G₀ hX hY hZ V A (SpaceMap aat) hπ
  obtain ⟨φ, hφ, eU, -⟩ := (algebraicSpace_etaleSite_comparison Y).1 U'
  let U : TotalSite := ⟨⟨U'.V, m, φ⟩, hφ⟩
  have h₀ : SpaceMap j.hom ≫ SpaceMap aat ≅ W.v ≫ G₀ :=
    Pseudofunctor.ofPresheafMapCompIsoOfEq hj
  let U₀ := Standard(UnprimedDiagram, U)
  obtain ⟨flip, he⟩ := pairPasting hX (Y := ofAlgSpace Y) (Z := ofAlgSpace Z)
    (Aug m) G₀ hY hZ V U₀ W d
  obtain ⟨s, t, ht⟩ := standardFibrePair hX (Y := ofAlgSpace Y) (Z := ofAlgSpace Z)
    (Aug m) G₀ hY hZ V U' U₀ eU W s'
    (fun y => hs W y ⟨⟨j, h₀⟩⟩) (flip x)
  let ψ : B.obj.left ⟶ U.obj.left := t.1
  let τ : W.v ≫ G₀ ≅ SpaceMap ψ.hom ≫ U₀.v := t.2.symm
  let l : U.obj.left ⟶ V.V := s.1
  let E₂ : U₀.v ≫ Aug m ≅ SpaceMap l.hom ≫ V.v := s.2.symm
  have hx := flip.injective ((he s t).trans ht)
  let w := B.obj.hom.hom ≫ ((PrimedDiagram).map ρ).hom
  have hw : w ≫ (p.app m).hom = ψ.hom ≫ φ.hom := by
    ext T y
    exact Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
      ((τ.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩)
  let r : B ⟶ PB p U := ObjectProperty.homMk
    { left := ObjectProperty.homMk (pullback.lift w ψ.hom hw)
      right := ρ
      w := by
        rw [Functor.id_map]
        exact ObjectProperty.hom_ext _ (pullback.lift_fst _ _ _) }
  have hr : r.hom.left ≫ SquareProjection p U = ψ := by
    apply ObjectProperty.hom_ext
    exact pullback.lift_snd w ψ.hom hw
  let k : relativeCechEtaleLift hS f hf a U V := ⟨l, E₂⟩
  refine ⟨U, k, r, ?_⟩
  exact (relativeCechSquarePullbackPair hS hS' f f' hf hf' h h' comm a a' b e v V B U r k ψ τ hr).trans hx

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.relativeCechSquareTwistedLift_transpose_isIso"]
theorem relativeCechSquareTwistedLift_transpose_isIso {p : _} {q : _}
    (v : relativeCechSquareHasPoints hS hS' f f' hf hf' h h' comm a a' b e p q)
    (T : Etale ⥤ Sheaf PrimedTotalTopology (Type (u + 1))) (i : TwistedSections T)
    (hi : TwistedRestriction T i)
    (ν : UnprimedLifts ⟶ T ⋙ (Ringed p).geometric.R) (hν : LeftUnitAgrees(p, v, i, ν))
    (V : Etale) :
    IsIso (((Ringed p).geometric.adj.homEquiv ((UnprimedLifts).obj V) (T.obj V)).symm
      (ν.app V)) := by
  let L := relativeCechLiftIdentification hS f hf a hX V
  let u := SimplicialSpaceEtaleSite.pullbackFunctor p
  have hu := SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p
  have := hu.1
  have := hu.2
  have formula (U : TotalSite) (B : PrimedTotalSite)
      (r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj p U)
      (k : relativeCechEtaleLift hS f hf a U V) :
      i V B ((T.obj V).obj.map r.op ((ν.app V).hom.app (op U) (L.inv.app (op U) k))) =
        restrictTwisted r (SimplicialSpaceEtaleSite.pullbackObj p U)
          (relativeCechSquarePullbackLift hS hS' f f' hf hf' h h' comm a a' b e v U V k) :=
    (hi V r _).trans (congrArg (fun t =>
      restrictTwisted r (SimplicialSpaceEtaleSite.pullbackObj p U) t) (hν V U k))
  refine HodgeAtoms.sheafPullback_transpose_isIso_of_local u _ PrimedTotalTopology
    ((UnprimedLifts).obj V) (T.obj V) (ν.app V) ?_ ?_
  · intro W t
    obtain ⟨B, γ, A, aat, s, ha, hs, hcov⟩ :=
      relativeCechSquareAtlasTriangle hS hS' f f' hf hf' a a' p W
    obtain ⟨U, k, r, hk⟩ := relativeCechSquareAtlasGeneration hX hS hS' f f' hf hf' h h' comm a a' b e
      v V B W.obj.right γ.hom.right A aat ha s hs (i V B ((T.obj V).obj.map γ.op t))
    have hB := (i V B).injective ((formula U B r k).trans hk)
    refine ⟨_, hcov, ?_⟩
    intro B₀ g hg
    obtain ⟨⟨⟩, j, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ g).mp hg
    refine ⟨U, j ≫ r, L.inv.app (op U) k, ?_⟩
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact congrArg ((T.obj V).obj.map j.op) hB
  · intro U y₁ y₂ B r hr
    let k := L.hom.app (op U) y₁
    let l := L.hom.app (op U) y₂
    have hky : L.inv.app (op U) k = y₁ :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id_app L (op U)) y₁
    have hly : L.inv.app (op U) l = y₂ :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id_app L (op U)) y₂
    let action := fun y => i V B ((T.obj V).obj.map r.op ((ν.app V).hom.app (op U) y))
    have hkl := (formula U B r k).symm.trans ((congrArg action hky).trans
      ((congrArg (i V B) hr).trans ((congrArg action hly.symm).trans (formula U B r l))))
    obtain ⟨U₀, j, r₀, hj, heq⟩ := pullbackLiftEqualize
      hS hS' f f' hf hf' h h' comm a a' b e v r k l hkl
    refine ⟨⊤, (PrimedTotalTopology).top_mem _, ?_⟩
    intro B₀ g _
    refine ⟨U₀, j, g ≫ r₀, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) hj), ?_⟩
    let res := ((UnprimedLifts).obj V).obj.map j.op
    exact (congrArg res hky.symm).trans ((L.inv.naturality_apply j.op k).symm.trans
      ((congrArg (L.inv.app (op U₀)) heq).trans
        ((L.inv.naturality_apply j.op l).trans (congrArg res hly))))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map from a section-pair sheaf to the inverse image of a
sheafified representable along the induced étale morphism is an isomorphism. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.relativeCechSquareAugmentation_sectionPairs_isIso"]
theorem relativeCechSquareAugmentation_sectionPairs_isIso (V : Etale) :
    IsIso (sectionPairsToEtaleInverseImage hX hX' h' V) := by
  haveI : HasWeakSheafify J' (Type (u + 1)) := (@instHasSheafifyType _ _ J').isRightAdjoint
  haveI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J' (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  haveI : HasPullbacks Etale := etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor h' hX hX') :=
    sectionPairFunctor_preservesPullbacks h' hX hX'
  have hsieve : ∀ (c : Etale) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : Etale, {a : d ⟶ c // S.arrows a}) =>
        (sectionPairFunctor h' hX hX').map i.2.1) := by
    intro c S hS
    have hcov := sectionPair_coveringSieve_epi h' hX hX' c S hS
    let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      Sigma.ι (fun j : Σ d : Etale, {a : d ⟶ c // S.arrows a} =>
        (sectionPairFunctor h' hX hX').obj j.1) ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
    apply epi_of_epi_fac (f := reindex) (h := Sigma.desc
      (fun i : (S.arrows.uncurry : Type _) => (sectionPairFunctor h' hX hX').map i.1.2))
    apply Sigma.hom_ext
    intro i
    simp [reindex]
  have hψ : sectionPairsToEtaleInverseImage hX hX' h' V =
      (inverse_image_sheafified_representable J J' (sectionPairFunctor h' hX hX')
        hsieve V).inv := by
    rw [inverse_image_sheafified_representable_inv, sectionPairsToEtaleInverseImage_eq]
    exact rfl
  rw [hψ]
  infer_instance

set_option quotPrecheck false in
local notation "LeftComposite" p:arg => (ε).comp (Ringed p)
set_option quotPrecheck false in
local notation "RightComposite" => (η).comp (ε')

set_option quotPrecheck false in
local notation "GeneratorMatch(" p ", " v ", " W ", " U ", " r ", " V ", " V' ", " k ", " k' ", " l ")" =>
  (restrictTwisted (r) (SimplicialSpaceEtaleSite.pullbackObj (p) (U))
    (relativeCechSquarePullbackLift hS hS' f f' hf hf' h h' comm a a' b e (v) (U) (V) (k)) =
      relativeCechSquareComposeLift hX hX' hS' f' hf' h' a' (W) (V) (V') (k') (l))

set_option quotPrecheck false in
local notation "LeftGenerator(" p ", " r ", " V ", " U ", " k ")" =>
  (let g := (Ringed (p)).geometric
   let A := (UnprimedLifts).obj (V)
   (g.L.obj A).obj.map (r).op
     ((g.adj.unit.app A).hom.app (op (U))
       ((relativeCechLiftIdentification hS f hf a hX (V)).inv.app (op (U)) (k))))

set_option quotPrecheck false in
local notation "RightGenerator(" V ", " V' ", " W ", " k' ", " l ")" =>
  (let γ := ((sheafificationAdjunction J' (Type _)).homEquiv
       (yoneda.obj (V')) ((sectionPairFunctor h' hX hX').obj (V))).symm (yonedaEquiv.symm (l))
   ((ε').geometric.L.map (γ ≫ sectionPairsToEtaleInverseImage hX hX' h' (V))).hom.app (op (W))
     ((relativeCechLiftIdentification hS' f' hf' a' hX' (V')).inv.app (op (W)) (k')))

set_option backward.isDefEq.respectTransparency false in
/-- Local generation for a geometric inverse image on sheaves of types: a section
of `g.L.obj F` over an object locally comes from the image of a section of
`g.L.obj (sheafified representable)` at a summand determined by a section of `F`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.relativeCechSquareAugmentation_localGen"]
theorem relativeCechSquareAugmentation_localGen :
    ∀ {C1 D1 : Type (u + 1)} [SmallCategory C1] [SmallCategory D1]
      {J1 : GrothendieckTopology C1} {K1 : GrothendieckTopology D1}
      (g : GeometricMorphism J1 K1) {Fsh : Sheaf J1 (Type (u + 1))} {U1 : D1}
      (y1 : (g.L.obj Fsh).obj.obj (op U1)),
      ∃ S ∈ K1 U1, ∀ ⦃U2 : D1⦄ (f : U2 ⟶ U1), S f →
        ∃ (V1 : C1) (a1 : Fsh.obj.obj (op V1))
          (p1 : (g.L.obj ((presheafToSheaf J1 (Type (u + 1))).obj
            (yoneda.obj V1))).obj.obj (op U2)),
          ((g.L.map (((sheafificationAdjunction J1 (Type (u + 1))).homEquiv
              (yoneda.obj V1) Fsh).symm (yonedaEquiv.symm a1))).hom.app (op U2)) p1 =
            ((g.L.obj Fsh).obj.map f.op) y1 := by
  intro C1 D1 _ _ J1 K1 g Fsh U1 y1
  letI : HasWeakSheafify J1 (Type (u + 1)) := (@instHasSheafifyType _ _ J1).isRightAdjoint
  letI : HasWeakSheafify K1 (Type (u + 1)) := (@instHasSheafifyType _ _ K1).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J1 (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K1 (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let Yf : (Σ (_ : Unit) (V : C1), Fsh.obj.obj (op V)) → Sheaf J1 (Type (u + 1)) :=
    fun i => (presheafToSheaf J1 (Type (u + 1))).obj (yoneda.obj i.2.1)
  let lv : ∀ {V : C1} {X : Sheaf J1 (Type (u + 1))}, X.obj.obj (op V) →
      ((presheafToSheaf J1 (Type (u + 1))).obj (yoneda.obj V) ⟶ X) := fun z =>
    ((sheafificationAdjunction J1 (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm z)
  let c : ∀ i, Yf i ⟶ Fsh := fun i => lv i.2.2
  have hN : ∀ {V : C1} {X X' : Sheaf J1 (Type (u + 1))} (φ : X ⟶ X') (z : X.obj.obj (op V)),
      lv (φ.hom.app (op V) z) = lv z ≫ φ := by
    intro V X X' φ z
    have h1 : yonedaEquiv.symm (φ.hom.app (op V) z) =
        yonedaEquiv.symm z ≫ φ.hom :=
      (yonedaEquiv_symm_naturality_right V φ.hom z).symm
    calc lv (φ.hom.app (op V) z) =
        ((sheafificationAdjunction J1 (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm z ≫ φ.hom) :=
      congrArg (((sheafificationAdjunction J1 (Type (u + 1))).homEquiv
        (yoneda.obj V) X').symm) h1
      _ = lv z ≫ φ :=
          (sheafificationAdjunction J1 _).homEquiv_naturality_right_symm _ _
  let canon : ∀ V : C1,
      ((presheafToSheaf J1 (Type (u + 1))).obj (yoneda.obj V)).obj.obj (op V) := fun V =>
    yonedaEquiv (((sheafificationAdjunction J1 (Type (u + 1))).homEquiv _ _)
      (𝟙 ((presheafToSheaf J1 (Type (u + 1))).obj (yoneda.obj V))))
  have hcanon : ∀ {V : C1} {X : Sheaf J1 (Type (u + 1))} (z : X.obj.obj (op V)),
      (lv z).hom.app (op V) (canon V) = z := by
    intro V X z
    have hlv_inj : Function.Injective
        (fun w : X.obj.obj (op V) => lv w) := by
      intro a b h
      have h2 := congrArg ((sheafificationAdjunction J1 (Type (u + 1))).homEquiv _ _) h
      simp only [lv, Equiv.apply_symm_apply] at h2
      exact yonedaEquiv.symm.injective h2
    apply hlv_inj
    have hlc : lv (X := (presheafToSheaf J1 (Type (u + 1))).obj (yoneda.obj V))
        (canon V) = 𝟙 _ := by
      simp [lv, canon]
    exact (hN (lv z) (canon V)).trans (by rw [hlc, Category.id_comp])
  have hLSJ : Sheaf.IsLocallySurjective (Sigma.desc c) := by
    refine ⟨?_⟩
    intro U s
    apply J1.superset_covering _ (J1.top_mem U)
    intro V f _
    refine ⟨(Sigma.ι Yf ⟨Unit.unit, V, Fsh.obj.map f.op s⟩).hom.app (op V) (canon V), ?_⟩
    have h1 : ((Sigma.desc c).hom.app (op V))
        ((Sigma.ι Yf ⟨Unit.unit, V, Fsh.obj.map f.op s⟩).hom.app (op V) (canon V)) =
        Fsh.obj.map f.op s := by
      have hcomp := congrArg (fun m => m.hom.app (op V) (canon V))
        (Sigma.ι_comp_desc c ⟨Unit.unit, V, Fsh.obj.map f.op s⟩)
      exact hcomp.trans (hcanon (Fsh.obj.map f.op s))
    exact h1
  have hEpiJ : Epi (Sigma.desc c) := (Sheaf.isLocallySurjective_iff_epi _).mp hLSJ
  have hEpiGL : Epi (g.L.map (Sigma.desc c)) := by
    letI : Functor.PreservesEpimorphisms g.L :=
      Functor.preservesEpimorphisms_of_adjunction g.adj
    letI : Epi (Sigma.desc c) := hEpiJ
    exact Functor.map_epi g.L _
  letI : PreservesColimitsOfSize.{u + 1, u + 1} g.L := g.adj.leftAdjoint_preservesColimits
  have hdescGL : Sigma.desc (fun i => g.L.map (c i)) =
      (PreservesCoproduct.iso g.L Yf).inv ≫ g.L.map (Sigma.desc c) := by
    rw [PreservesCoproduct.iso_inv]
    exact (sigmaComparison_map_desc g.L Yf Fsh c).symm
  have hEpiDescGL : Epi (Sigma.desc (fun i => g.L.map (c i))) := by
    rw [hdescGL]
    letI : Epi (g.L.map (Sigma.desc c)) := hEpiGL
    infer_instance
  obtain ⟨S, hS, hSY⟩ := Stacks.CategoryTheory.Sheaf.exists_sieve_of_isLocallySurjective_sigmaDesc
    (fun i => g.L.map (c i)) ((Sheaf.isLocallySurjective_iff_epi _).2 hEpiDescGL) y1
  refine ⟨S, hS, ?_⟩
  intro U2 f hf
  obtain ⟨i, p1, hp⟩ := hSY f hf
  refine ⟨i.2.1, i.2.2, p1, ?_⟩
  exact hp

set_option backward.isDefEq.respectTransparency false in
theorem relativeCechSquareRightGenerators (V : Etale) (Wf : PrimedTotalSite)
    (qR : ((PrimedInverseImage).obj V).obj.obj (op Wf)) :
    ∃ S ∈ PrimedTotalTopology Wf, ∀ ⦃Wf' : PrimedTotalSite⦄ (t : Wf' ⟶ Wf), S t →
      ∃ (V' : Etale') (k' : relativeCechEtaleLift hS' f' hf' a' Wf' V')
        (l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op V')),
        RightGenerator(V, V', Wf', k', l) = ((PrimedInverseImage).obj V).obj.map t.op qR := by
  obtain ⟨S2, hS2, hgen2⟩ := relativeCechSquareAugmentation_localGen (ε').geometric
    (Fsh := (η).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)))
    (U1 := Wf) qR
  refine ⟨S2, hS2, ?_⟩
  intro Wf' t ht
  obtain ⟨V', bsec, p', eq2⟩ := hgen2 t ht
  haveI hψiso : IsIso (sectionPairsToEtaleInverseImage hX hX' h' V) :=
    relativeCechSquareAugmentation_sectionPairs_isIso hX hX' h' V
  let l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op V') :=
    (asIso (sectionPairsToEtaleInverseImage hX hX' h' V)).inv.hom.app (op V') bsec
  have hlψ : (sectionPairsToEtaleInverseImage hX hX' h' V).hom.app (op V') l = bsec := by
    haveI := hψiso
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom
        (asIso (sectionPairsToEtaleInverseImage hX hX' h' V)).inv_hom_id) (op V')) bsec
    show (sectionPairsToEtaleInverseImage hX hX' h' V).hom.app (op V')
      ((asIso (sectionPairsToEtaleInverseImage hX hX' h' V)).inv.hom.app (op V') bsec) = bsec
    exact h
  let k' : relativeCechEtaleLift hS' f' hf' a' Wf' V' :=
    (relativeCechLiftIdentification hS' f' hf' a' hX' V').hom.app (op Wf') p'
  refine ⟨V', k', l, ?_⟩
  have hRG : RightGenerator(V, V', Wf', k', l) =
      ((RightComposite).geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.map t.op qR := by
    let lv' : ∀ {V0 : Etale'} {X : Sheaf J' (Type (u + 1))}, X.obj.obj (op V0) →
        ((presheafToSheaf J' (Type (u + 1))).obj (yoneda.obj V0) ⟶ X) :=
      fun {V0} {X} z => ((sheafificationAdjunction J' (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm z)
    have hNJ' : ∀ {V0 : Etale'} {X X' : Sheaf J' (Type (u + 1))} (φ : X ⟶ X')
        (z : X.obj.obj (op V0)), lv' (φ.hom.app (op V0) z) = lv' z ≫ φ := by
      intro V0 X X' φ z
      have h1 : yonedaEquiv.symm (φ.hom.app (op V0) z) =
          yonedaEquiv.symm z ≫ φ.hom :=
        (yonedaEquiv_symm_naturality_right V0 φ.hom z).symm
      calc lv' (φ.hom.app (op V0) z) =
          ((sheafificationAdjunction J' (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm z ≫ φ.hom) :=
        congrArg (((sheafificationAdjunction J' (Type (u + 1))).homEquiv
          (yoneda.obj V0) X').symm) h1
        _ = lv' z ≫ φ :=
            (sheafificationAdjunction J' _).homEquiv_naturality_right_symm _ _
    have hγ : lv' l ≫ sectionPairsToEtaleInverseImage hX hX' h' V = lv' bsec := by
      rw [← hNJ' (sectionPairsToEtaleInverseImage hX hX' h' V) l, hlψ]
    have h1 : RightGenerator(V, V', Wf', k', l) =
        ((ε').geometric.L.map (lv' bsec)).hom.app (op Wf') p' := by
      show ((ε').geometric.L.map
          (lv' l ≫ sectionPairsToEtaleInverseImage hX hX' h' V)).hom.app (op Wf')
          ((relativeCechLiftIdentification hS' f' hf' a' hX' V').inv.app (op Wf') k') = _
      rw [hγ]
      congr 1
      simp [k']
    exact h1.trans eq2
  exact hRG

set_option backward.isDefEq.respectTransparency false in
private theorem rightGeneratorChange (V : Etale) (W : PrimedTotalSite) {U U' : Etale'}
    (j : U ⟶ U') (k : relativeCechEtaleLift hS' f' hf' a' W U)
    (l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op U')) :
    RightGenerator(V, U', W, (relativeCechEtaleLiftPostcompose hS' f' hf' a' hX' j k), l) =
      RightGenerator(V, U, W, k, (((sectionPairFunctor h' hX hX').obj V).obj.map j.op l)) := by
  let P := (sectionPairFunctor h' hX hX').obj V
  let S := presheafToSheaf J' (Type (u + 1))
  let g := (ε').geometric
  let ψ := sectionPairsToEtaleInverseImage hX hX' h' V
  let lv := fun {A : Etale'} (z : P.obj.obj (op A)) =>
    ((sheafificationAdjunction J' (Type (u + 1))).homEquiv (yoneda.obj A) P).symm
      (yonedaEquiv.symm z)
  have hnat : lv (P.obj.map j.op l) = S.map (yoneda.map j) ≫ lv l := by
    unfold lv
    erw [← yonedaEquiv_symm_naturality_left j P.obj l]
    exact (sheafificationAdjunction J' _).homEquiv_naturality_left_symm _ _
  let y := (relativeCechLiftIdentification hS' f' hf' a' hX' U).inv.app (op W) k
  let z := (g.L.map (S.map (yoneda.map j))).hom.app (op W) y
  let L := relativeCechLiftIdentification hS' f' hf' a' hX' U'
  have hz : L.hom.app (op W) z = relativeCechEtaleLiftPostcompose hS' f' hf' a' hX' j k :=
    (relativeCechLiftIdentification_spec hS' f' hf' a' hX').1 j W k
  change (g.L.map (lv l ≫ ψ)).hom.app (op W) (L.inv.app (op W) _) =
    (g.L.map (lv (P.obj.map j.op l) ≫ ψ)).hom.app (op W) y
  rw [← hz, hnat, Category.assoc, g.L.map_comp (S.map (yoneda.map j)) (lv l ≫ ψ)]
  exact congrArg ((g.L.map (lv l ≫ ψ)).hom.app (op W))
    (ConcreteCategory.congr_hom (Iso.hom_inv_id_app L (op W)) z)

set_option backward.isDefEq.respectTransparency false in
private theorem rightGeneratorEq (V : Etale) (W : PrimedTotalSite)
    (U₁ U₂ : Etale') (k₁ : relativeCechEtaleLift hS' f' hf' a' W U₁)
    (k₂ : relativeCechEtaleLift hS' f' hf' a' W U₂)
    (l₁ : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op U₁))
    (l₂ : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op U₂))
    (he : relativeCechSquareComposeLift hX hX' hS' f' hf' h' a' W V U₁ k₁ l₁ =
      relativeCechSquareComposeLift hX hX' hS' f' hf' h' a' W V U₂ k₂ l₂) :
    RightGenerator(V, U₁, W, k₁, l₁) = RightGenerator(V, U₂, W, k₂, l₂) := by
  let n := W.obj.right
  let Z := (PrimedDiagram).obj n
  let hZ := algebraicSpace_isDeligneMumford Z
  let W₀ := Standard(PrimedDiagram, W)
  let g := Aug' n
  let P := (sectionPairFunctor h' hX hX').obj V
  let c := associator W₀.v g h'
  obtain ⟨flip, -, hflip⟩ := sectionPairTwistedEquiv hX hZ (g ≫ h') V W₀ c
  let pair := fun (U : Etale') (k : relativeCechEtaleLift hS' f' hf' a' W U) =>
    (⟨k.liftedMap, k.comparison.symm⟩ : (sectionPairPresheaf g U hX' hZ).obj (op W₀))
  have hp (U : Etale') (k : relativeCechEtaleLift hS' f' hf' a' W U) (l : P.obj.obj (op U)) :
      etaleCompositeSectionPair h' g hX hX' hZ V U W₀ l (pair U k) =
        flip (relativeCechSquareComposeLift hX hX' hS' f' hf' h' a' W V U k l) := by
    let q := etaleCompositeSectionPair h' g hX hX' hZ V U W₀ l (pair U k)
    rw [relativeCechSquareComposeLift_def]
    symm
    refine hflip _ q (show k.liftedMap ≫ l.1 = q.1 from rfl) ?_
    intro T x
    apply heq_of_eq
    symm
    have hc : (c.hom.as.app T).toNatTrans.app x ≫ (q.2.inv.as.app T).toNatTrans.app x =
        (q.2.inv.as.app T).toNatTrans.app x := by
      dsimp only [c]
      erw [Cat.associator_hom_app]
      simp
    refine hc.trans ((flippedComposite hX h' g hX' hZ V U W₀ l (pair U k) T x).trans ?_)
    let E := whiskerRightIso k.comparison h' ≪≫ associator (SpaceMap k.liftedMap.hom) U.v h'
    have hE : (E.hom.as.app T).toNatTrans.app x =
        (h'.app T).toFunctor.map ((k.comparison.hom.as.app T).toNatTrans.app x) := by
      dsimp only [E, Iso.trans_hom, Bicategory.whiskerRightIso_hom]
      erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app]
      simp
    let ψ : U.v ≫ h' ≅ SpaceMap l.1.hom ≫ V.v := l.2.symm
    refine (congrArg (· ≫ (l.2.inv.as.app T).toNatTrans.app
      (((SpaceMap k.liftedMap.hom).app T).toFunctor.obj x)) hE.symm).trans
        ((pasteLiftComparison_app k.liftedMap l.1 E ψ T x).symm.trans ?_)
    simp only [E, ψ, Iso.trans_hom, Category.assoc]
  obtain ⟨U, j₁, j₂, t, hl, ht₁, ht₂⟩ :=
    etaleCompositeSectionPair_commonChart h' g hX hX' hZ V W₀ U₁ U₂ l₁ l₂ (pair U₁ k₁)
      (pair U₂ k₂) ((hp U₁ k₁ l₁).trans ((congrArg flip he).trans (hp U₂ k₂ l₂).symm))
  let unpair := fun (U : Etale') (t : (sectionPairPresheaf g U hX' hZ).obj (op W₀)) =>
    (⟨t.1, t.2.symm⟩ : relativeCechEtaleLift hS' f' hf' a' W U)
  let k := unpair U t
  have h₁ : relativeCechEtaleLiftPostcompose hS' f' hf' a' hX' j₁ k = k₁ :=
    congrArg (unpair U₁) ht₁
  have h₂ : relativeCechEtaleLiftPostcompose hS' f' hf' a' hX' j₂ k = k₂ :=
    congrArg (unpair U₂) ht₂
  rw [← h₁, ← h₂]
  exact (rightGeneratorChange hX hX' hS' f' hf' h' a' V W j₁ k l₁).trans
    ((congrArg (fun l : P.obj.obj (op U) => RightGenerator(V, U, W, k, l)) hl).trans
      (rightGeneratorChange hX hX' hS' f' hf' h' a' V W j₂ k l₂).symm)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.0.HodgeAtoms.Stack.relativeCechSquareTwistedLift_rightMap_isIso"]
theorem relativeCechSquareTwistedLift_rightMap_isIso
    (T : Etale ⥤ Sheaf PrimedTotalTopology (Type (u + 1))) (i : TwistedSections T)
    (hi : TwistedRestriction T i)
    (μ : PrimedInverseImage ⟶ T) (hμ : RightMapAgrees(i, μ)) (V : Etale) :
    IsIso (μ.app V) := by
  let Q := (PrimedInverseImage).obj V
  let m : Q ⟶ T.obj V := μ.app V
  have hmono : Mono m := by
    constructor
    intro R a₁ a₂ he
    apply Sheaf.hom_ext
    ext W w
    cases W with | op W =>
    let y₁ := a₁.hom.app (op W) w
    let y₂ := a₂.hom.app (op W) w
    have hy : m.hom.app (op W) y₁ = m.hom.app (op W) y₂ :=
      congrArg (fun j => j.hom.app (op W) w) he
    obtain ⟨S₁, hs₁, g₁⟩ := relativeCechSquareRightGenerators hX hX' hS' f' hf' h' a' V W y₁
    obtain ⟨S₂, hs₂, g₂⟩ := relativeCechSquareRightGenerators hX hX' hS' f' hf' h' a' V W y₂
    apply Q.property.isSeparated W (S₁ ⊓ S₂) ((PrimedTotalTopology).intersection_covering hs₁ hs₂) y₁ y₂
    intro W₀ j hj
    obtain ⟨U₁, k₁, l₁, eq₁⟩ := g₁ j hj.1
    obtain ⟨U₂, k₂, l₂, eq₂⟩ := g₂ j hj.2
    have hm : m.hom.app (op W₀) (Q.obj.map j.op y₁) = m.hom.app (op W₀) (Q.obj.map j.op y₂) :=
      (m.hom.naturality_apply j.op y₁).trans ((congrArg ((T.obj V).obj.map j.op) hy).trans
        (m.hom.naturality_apply j.op y₂).symm)
    refine eq₁.symm.trans ((rightGeneratorEq hX hX' hS' f' hf' h' a' V W₀ U₁ U₂ k₁ k₂ l₁ l₂ ?_).trans eq₂)
    refine (hμ V U₁ W₀ k₁ l₁).symm.trans (Eq.trans ?_ (hμ V U₂ W₀ k₂ l₂))
    exact congrArg (i V W₀) ((congrArg (m.hom.app (op W₀)) eq₁).trans
      (hm.trans (congrArg (m.hom.app (op W₀)) eq₂.symm)))
  have hepi : Epi m := by
    constructor
    intro target a₁ a₂ he
    apply Sheaf.hom_ext
    ext W₀ t
    cases W₀ with | op W₀ =>
    let D' := PrimedDiagram
    let n := W₀.obj.right
    let W₀' := Standard(PrimedDiagram, W₀)
    have hSheaf := SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D' n target
    obtain ⟨W₁, f₁, eW₀, V', k', l, hcov, hcomp_eq⟩ :=
      relativeCechSquareTwistedLift_locally_factor hX hX' hS' f' hf' h' a' W₀ V (i V W₀ t)
    let W := (SimplicialSpaceEtaleSite.degreeInclusion D' n).obj W₁
    let r : W ⟶ W₀ := (SimplicialSpaceEtaleSite.degreeInclusion D' n).map f₁ ≫ eW₀.hom
    let y : Q.obj.obj (op W) := RightGenerator(V, V', W, k', l)
    have hy : (T.obj V).obj.map r.op t = m.hom.app (op W) y :=
      (i V W).injective ((hi V r t).trans (hcomp_eq.trans (hμ V V' W k' l).symm))
    let t₁ := a₁.hom.app (op W₀) t
    let t₂ := a₂.hom.app (op W₀) t
    have hr_eq : target.obj.map r.op t₁ = target.obj.map r.op t₂ := by
      refine (a₁.hom.naturality_apply r.op t).symm.trans (Eq.trans ?_ (a₂.hom.naturality_apply r.op t))
      rw [hy]
      exact congrArg (fun j => j.hom.app (op W) y) he
    let x₁ : ((SimplicialSpaceEtaleSite.degreeInclusion D' n).op ⋙ target.obj).obj (op W₀') :=
      target.obj.map eW₀.hom.op t₁
    let x₂ : ((SimplicialSpaceEtaleSite.degreeInclusion D' n).op ⋙ target.obj).obj (op W₀') :=
      target.obj.map eW₀.hom.op t₂
    have hx_eq : x₁ = x₂ := by
      apply hSheaf.isSeparated W₀' (Sieve.ofArrows (fun _ : Unit => W₁) (fun _ => f₁)) hcov x₁ x₂
      intro Z g hg
      obtain ⟨_, g', _, ⟨⟨⟩⟩, rfl⟩ := hg
      change target.obj.map ((SimplicialSpaceEtaleSite.degreeInclusion D' n).map (g' ≫ f₁)).op
          (target.obj.map eW₀.hom.op t₁) =
        target.obj.map ((SimplicialSpaceEtaleSite.degreeInclusion D' n).map (g' ≫ f₁)).op
          (target.obj.map eW₀.hom.op t₂)
      simp only [Functor.map_comp, op_comp, ConcreteCategory.comp_apply]
      have hcomp_r (t : target.obj.obj (op W₀)) :
          target.obj.map ((SimplicialSpaceEtaleSite.degreeInclusion D' n).map f₁).op
            (target.obj.map eW₀.hom.op t) = target.obj.map r.op t := by
        change (target.obj.map eW₀.hom.op ≫
          target.obj.map ((SimplicialSpaceEtaleSite.degreeInclusion D' n).map f₁).op) t = _
        rw [← Functor.map_comp, ← op_comp]
      rw [hcomp_r t₁, hcomp_r t₂, hr_eq]
    have hinv (t : target.obj.obj (op W₀)) :
        target.obj.map eW₀.inv.op (target.obj.map eW₀.hom.op t) = t := by
      change (target.obj.map eW₀.hom.op ≫ target.obj.map eW₀.inv.op) t = t
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, eW₀.inv_hom_id, op_id,
        CategoryTheory.Functor.map_id]
      rfl
    exact (hinv t₁).symm.trans ((congrArg (target.obj.map eW₀.inv.op) hx_eq).trans (hinv t₂))
  exact isIso_of_mono_of_epi m


end AugmentationComparison
end Square

end HodgeAtoms.Stack

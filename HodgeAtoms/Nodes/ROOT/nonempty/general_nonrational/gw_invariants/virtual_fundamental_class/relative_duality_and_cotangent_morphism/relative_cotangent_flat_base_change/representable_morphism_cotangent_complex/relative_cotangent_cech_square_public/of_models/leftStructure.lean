module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.commonGenerators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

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
local notation "EtaleYoneda" => yoneda ⋙ presheafToSheaf J (Type _)
set_option quotPrecheck false in
local notation "UnprimedLifts" => EtaleYoneda ⋙ (ε).geometric.L
local notation "UnprimedStructure" => structureSheafCommRing X.toSchPseudofunctor

set_option quotPrecheck false in
local notation "LeftGeneratorAm(" π ", " r ", " V ", " U ", " k ")" =>
  (let g := (Ringed (π)).geometric
   let A := (UnprimedLifts).obj (V)
   (g.L.obj A).obj.map (r).op
     ((g.adj.unit.app A).hom.app (op (U))
       ((relativeCechLiftIdentification hS f hf a hX (V)).inv.app (op (U)) (k))))
set_option quotPrecheck false in
local notation "FunctionSection(" V ", " s ")" =>
  ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op (V)) (s))
set_option quotPrecheck false in
local notation "FunctionProbe(" V ", " s ")" =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj (V))
    ((sheafCompose J (forget CommRingCat)).obj UnprimedStructure)).symm
      (yonedaEquiv.symm (FunctionSection(V, s)))
set_option quotPrecheck false in
local notation "PullbackProbe(" g ", " W ", " V ", " z ", " s ")" =>
  (((g).L.map (FunctionProbe(V, s))).hom.app (op (W)) (z))
set_option quotPrecheck false in
local notation "PullbackFunction(" W ", " m ", " s ")" =>
  ((toSheafify DMTotalTopology (SimplicialSpaceEtaleSite.structurePresheaf DM ⋙
    commRingUniverseLift.{0,_})).app (op (W)) (ULift.up (globalFunctionsMap (m).hom (s))))

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the left composite sends the pulled-back function `s` at a
left generator to the sheafified pullback of `s` along the restricted pullback lift. -/
theorem relativeCechSquareAugmentation_leftStructure_app_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (U : TotalSite) (W : DMTotalSite) (r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
    (V : Etale) (k : relativeCechEtaleLift hS f hf a U V) (s : globalFunctions V.V.obj) :
    ((ε).comp (Ringed π)).structureMap.hom.app (op W)
      (PullbackProbe(((ε).comp (Ringed π)).geometric, W, V, LeftGeneratorAm(π, r, V, U, k), s)) =
      PullbackFunction(W, (restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k)).1, s) := by
  let g := (Ringed π).geometric
  let A := (UnprimedLifts).obj V
  let x := (relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k
  let pb := SimplicialSpaceEtaleSite.pullbackObj π U
  let uSec := (g.adj.unit.app A).hom.app (op U) x
  have hgen : LeftGeneratorAm(π, r, V, U, k) = (g.L.obj A).obj.map r.op uSec := rfl
  let pbLift :=
    relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k
  have hLift1 : pbLift.1 = SquareProjection π U ≫ k.liftedMap :=
    relativeCechSquarePullbackLift_ofModels_fst hS f f' hf h h' comm a t' Am eAm b e π v U V k
  have hRest1 : (restrictTwistedAm f' h' t' Am eAm r pbLift).1 = r.hom.left ≫ pbLift.1 := by
    rfl
  have hfst : (restrictTwistedAm f' h' t' Am eAm r pbLift).1 =
      r.hom.left ≫ (SquareProjection π U ≫ k.liftedMap) := by
    rw [hRest1, hLift1]
  have hspec := (relativeCechLiftIdentification_spec hS f hf a hX).2 V U k s
  have hprobe :=
    (((ε).comp (Ringed π)).geometric.L.map (FunctionProbe(V, s))).hom.naturality_apply r.op uSec
  have hstruct :=
    ((ε).comp (Ringed π)).structureMap.hom.naturality_apply r.op
      ((((ε).comp (Ringed π)).geometric.L.map (FunctionProbe(V, s))).hom.app (op pb) uSec)
  rw [hgen]
  change ((ε).comp (Ringed π)).structureMap.hom.app (op W)
      ((((ε).comp (Ringed π)).geometric.L.map (FunctionProbe(V, s))).hom.app (op W)
        ((((ε).comp (Ringed π)).geometric.L.obj
            ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.map r.op uSec)) = _
  rw [hprobe]
  refine hstruct.trans ?_
  let t := ULift.up (globalFunctionsMap (SquareProjection π U ≫ k.liftedMap).hom s)
  have hcore :
      ((ε).comp (Ringed π)).structureMap.hom.app (op pb)
        ((((ε).comp (Ringed π)).geometric.L.map (FunctionProbe(V, s))).hom.app (op pb) uSec) =
      (toSheafify DMTotalTopology
        (SimplicialSpaceEtaleSite.structurePresheaf DM ⋙ commRingUniverseLift.{0, _})).app
          (op pb) t := by
    letI : @BraidedCategory (Sheaf J (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology DA)
        (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf DMTotalTopology (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let U1 := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J).functor ⋙
      CommRingObjCat.forget _
    let U2 := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1}
      (SimplicialSpaceEtaleSite.topology DA)).functor ⋙
      CommRingObjCat.forget _
    let U3 := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1}
      DMTotalTopology).functor ⋙ CommRingObjCat.forget _
    let muE := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (ε).geometric).hom.app _ ≫ U2.map (ε).structureMap
    let muR := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (Ringed π).geometric).hom.app _ ≫ U3.map (Ringed π).structureMap
    let muC := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        ((ε).comp (Ringed π)).geometric).hom.app _ ≫ U3.map ((ε).comp (Ringed π)).structureMap
    let FF := sheafCompose J (forget CommRingCat.{u + 1})
    let GG := sheafCompose (SimplicialSpaceEtaleSite.topology DA)
      (forget CommRingCat.{u + 1})
    let βε := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        (ε).geometric).homEquiv (structureSheafCommRing X.toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.structureSheaf DA) (ε).structureMap
    let s' : ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶
        (ε).geometric.R.obj (GG.obj
          (SimplicialSpaceEtaleSite.structureSheaf DA)) :=
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm ((FF.map βε).hom.app (op V)
          ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s)))
    let τ := ((ε).geometric.adj.homEquiv _ _).symm s'
    have hτ : τ.hom.app (op U) x =
        (toSheafify (SimplicialSpaceEtaleSite.topology DA)
          (SimplicialSpaceEtaleSite.structurePresheaf DA ⋙
            commRingUniverseLift.{0, u + 1})).app (op U)
          (ULift.up (globalFunctionsMap k.liftedMap.hom s)) := hspec
    have hidC : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        ((ε).comp (Ringed π)).geometric).hom.app
          (structureSheafCommRing X.toSchPseudofunctor) = 𝟙 _ := by
      ext W y
      rfl
    have hidE : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (ε).geometric).hom.app (structureSheafCommRing X.toSchPseudofunctor) = 𝟙 _ := by
      ext W y
      rfl
    have hidR : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (Ringed π).geometric).hom.app
          ((Sheaf.ringedInverseImage (ε).geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor)) = 𝟙 _ := by
      ext W y
      rfl
    have hμsplit : muC = (Ringed π).geometric.L.map muE ≫ muR := by
      have hnat := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (Ringed π).geometric).hom.naturality (ε).structureMap
      dsimp only [Functor.comp_map] at hnat
      have hcompU : U3.map ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
          (ε).geometric (Ringed π).geometric).hom.app
            (structureSheafCommRing X.toSchPseudofunctor)) =
          (Ringed π).geometric.L.map (𝟙 _) := by
        ext W y
        rfl
      have hcomp_id :
          (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            ((ε).comp (Ringed π)).geometric).hom.app
              (structureSheafCommRing X.toSchPseudofunctor) ≫
            U3.map ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
              (ε).geometric (Ringed π).geometric).hom.app
                (structureSheafCommRing X.toSchPseudofunctor)) =
          (Ringed π).geometric.L.map
              ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
                (ε).geometric).hom.app (structureSheafCommRing X.toSchPseudofunctor)) ≫
            (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
              (Ringed π).geometric).hom.app
                ((Sheaf.ringedInverseImage (ε).geometric).obj
                  (structureSheafCommRing X.toSchPseudofunctor)) := by
        rw [hidE, hidR, hidC, hcompU, Category.id_comp]
        exact (Category.comp_id _).symm
      change (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
          ((ε).comp (Ringed π)).geometric).hom.app
            (structureSheafCommRing X.toSchPseudofunctor) ≫
          U3.map ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
              (ε).geometric (Ringed π).geometric).hom.app
                (structureSheafCommRing X.toSchPseudofunctor) ≫
            (Sheaf.ringedInverseImage (Ringed π).geometric).map (ε).structureMap ≫
              (Ringed π).structureMap) =
        (Ringed π).geometric.L.map muE ≫ muR
      simp only [Functor.map_comp, ← Category.assoc]
      rw [hcomp_id, Category.assoc ((Ringed π).geometric.L.map _)]
      erw [← hnat]
      rw [← Category.assoc, ← Category.assoc, ← (Ringed π).geometric.L.map_comp]
      rfl
    have hmuC : muC = U3.map ((ε).comp (Ringed π)).structureMap := by
      show (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
          ((ε).comp (Ringed π)).geometric).hom.app _ ≫
          U3.map ((ε).comp (Ringed π)).structureMap = U3.map ((ε).comp (Ringed π)).structureMap
      rw [hidC, Category.id_comp]
    have hLHS : ((ε).comp (Ringed π)).structureMap.hom.app (op pb)
        ((((ε).comp (Ringed π)).geometric.L.map (FunctionProbe(V, s))).hom.app (op pb) uSec) =
        (muC).hom.app (op pb)
          ((((ε).comp (Ringed π)).geometric.L.map (FunctionProbe(V, s))).hom.app (op pb) uSec) := by
      rw [hmuC]
      rfl
    have hagree : muE = ((ε).geometric.adj.homEquiv
        (FF.obj (structureSheafCommRing X.toSchPseudofunctor))
        (GG.obj (SimplicialSpaceEtaleSite.structureSheaf DA))).symm
        (U1.map βε ≫ (Sheaf.RingedToposMorphism.underlyingDirectImageIdentification
          (ε).geometric).inv.app
            (SimplicialSpaceEtaleSite.structureSheaf DA)) := by
      have h := (Sheaf.RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement
        (ε).geometric (structureSheafCommRing X.toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.structureSheaf DA)).2 βε
      rw [show βε = (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (ε).geometric).homEquiv _ _ (ε).structureMap from rfl,
        Equiv.symm_apply_apply] at h
      exact h
    have hs'eq : s' = FunctionProbe(V, s) ≫ (U1.map βε ≫
        (Sheaf.RingedToposMorphism.underlyingDirectImageIdentification
          (ε).geometric).inv.app
            (SimplicialSpaceEtaleSite.structureSheaf DA)) := by
      apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).injective
      show (sheafificationAdjunction J (Type (u + 1))).homEquiv _ _
          (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm ((FF.map βε).hom.app (op V)
              ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s)))) = _
      rw [Equiv.apply_symm_apply,
        (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right,
        Equiv.apply_symm_apply]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, CategoryTheory.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hτmap : (ε).geometric.L.map (FunctionProbe(V, s)) ≫ muE = τ := by
      show (ε).geometric.L.map (FunctionProbe(V, s)) ≫ muE =
        ((ε).geometric.adj.homEquiv _ _).symm s'
      rw [hs'eq, Adjunction.homEquiv_naturality_left_symm, hagree]
    have hm : (Ringed π).geometric.L.map
        ((ε).geometric.L.map (FunctionProbe(V, s))) ≫ muC =
        (Ringed π).geometric.L.map τ ≫ muR := by
      rw [hμsplit, ← Category.assoc, ← (Ringed π).geometric.L.map_comp, hτmap]
    have hE : ∀ {A E : Sheaf (SimplicialSpaceEtaleSite.topology DA)
        (Type (u + 1))} {D B : Sheaf DMTotalTopology (Type (u + 1))}
        (x : A.obj.obj (op U)) (l : g.L.obj A ⟶ D) (c : D ⟶ B) (t : A ⟶ E)
        (b : g.L.obj E ⟶ B) (h : l ≫ c = g.L.map t ≫ b),
        c.hom.app (op pb) (l.hom.app (op pb) ((g.adj.unit.app A).hom.app (op U) x)) =
        ((g.adj.homEquiv E B b)).hom.app (op U) (t.hom.app (op U) x) := by
      intro A E D B x l c t b h
      exact congrArg (fun (m : A ⟶ g.R.obj B) => m.hom.app (op U) x)
        (((g.adj.homEquiv_unit A B (l ≫ c)).symm.trans
          (congrArg (g.adj.homEquiv A B) h)).trans (g.adj.homEquiv_naturality_left t b))
    refine hLHS.trans ?_
    change muC.hom.app (op pb)
        (((Ringed π).geometric.L.map ((ε).geometric.L.map (FunctionProbe(V, s)))).hom.app
          (op pb) uSec) = _
    refine (hE x (g.L.map ((ε).geometric.L.map (FunctionProbe(V, s)))) muC τ muR hm).trans ?_
    rw [hτ]
    refine (simplicialRingedToposMorphism_underlying_transpose π (op U)
      ((toSheafify (SimplicialSpaceEtaleSite.topology DA)
        (SimplicialSpaceEtaleSite.structurePresheaf DA ⋙
          commRingUniverseLift.{0, u + 1})).app (op U)
        (ULift.up (globalFunctionsMap k.liftedMap.hom s)))).trans ?_
    have hsec2 := relativeCechSquareAugmentation_simplicialMap_app_toSheafify
      π U (ULift.up (globalFunctionsMap k.liftedMap.hom s))
    rw [hsec2]
    have hz2 := relativeCechSquareAugmentation_structurePresheafMap_app_up
      π U k.liftedMap s
    rw [hz2]
  refine congrArg
      ((SimplicialSpaceEtaleSite.structureSheaf DM).obj.map r.op) hcore |>.trans ?_
  have hη :=
    (toSheafify DMTotalTopology
      (SimplicialSpaceEtaleSite.structurePresheaf DM ⋙ commRingUniverseLift.{0, _})).naturality_apply
      r.op t
  change (sheafify DMTotalTopology
      (SimplicialSpaceEtaleSite.structurePresheaf DM ⋙ commRingUniverseLift.{0, _})).map r.op
    ((toSheafify DMTotalTopology
      (SimplicialSpaceEtaleSite.structurePresheaf DM ⋙ commRingUniverseLift.{0, _})).app
        (op pb) t) = _
  rw [← hη]
  have hsrc : SimplicialSpaceEtaleSite.source.map r = r.hom.left := rfl
  have hhom : (restrictTwistedAm f' h' t' Am eAm r pbLift).1.hom =
      (SimplicialSpaceEtaleSite.source.map r).hom ≫ (SquareProjection π U ≫ k.liftedMap).hom := by
    rw [hsrc, hfst]
    rfl
  have hfun := globalFunctionsMap_comp_apply
    (SimplicialSpaceEtaleSite.source.map r).hom (SquareProjection π U ≫ k.liftedMap).hom s
  have hpresheaf :
      (SimplicialSpaceEtaleSite.structurePresheaf DM ⋙ commRingUniverseLift.{0, _}).map r.op t =
        ULift.up (globalFunctionsMap (restrictTwistedAm f' h' t' Am eAm r pbLift).1.hom s) := by
    dsimp only [t]
    change ULift.up (globalFunctionsMap (SimplicialSpaceEtaleSite.source.map r).hom
        (globalFunctionsMap (SquareProjection π U ≫ k.liftedMap).hom s)) = _
    exact congrArg ULift.up (hfun.trans (congrArg (fun φ => globalFunctionsMap φ s) hhom.symm))
  rw [hpresheaf]

set_option backward.isDefEq.respectTransparency false in
/-- An invertible 2-morphism between two left composites commutes with evaluating
pulled-back function probes. -/
theorem relativeCechSquareAugmentation_ringedEvaluation_compare_am
    {π π₂ : DM ⟶ DA}
    (α : GeometricMorphism.Iso ((ε).comp (Ringed π)).geometric ((ε).comp (Ringed π₂)).geometric)
    (W : DMTotalSite) (V : Etale)
    (z : (((ε).comp (Ringed π)).geometric.L.obj ((EtaleYoneda).obj V)).obj.obj (op W))
    (s : globalFunctions V.V.obj) :
    ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison α).hom.app
      UnprimedStructure).hom.app (op W) (PullbackProbe(((ε).comp (Ringed π)).geometric, W, V, z, s)) =
      PullbackProbe(((ε).comp (Ringed π₂)).geometric, W, V,
        (α.alpha.hom.app ((EtaleYoneda).obj V)).hom.app (op W) z, s) := by
  have h₁ := α.alpha.hom.naturality (FunctionProbe(V, s))
  have h₂ := NatTrans.congr_app (congrArg InducedCategory.Hom.hom h₁) (op W)
  exact ConcreteCategory.congr_hom h₂ z

set_option backward.isDefEq.respectTransparency false in
/-- Every section of the left composite inverse image of the structure sheaf is
locally a pulled-back function probe at a left generator. -/
theorem ringedGenerators_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (W : DMTotalSite)
    (y : ((Sheaf.ringedInverseImage ((ε).comp (Ringed π)).geometric).obj
      UnprimedStructure).obj.obj (op W)) :
    ∃ S ∈ DMTotalTopology W, ∀ ⦃W₀ : DMTotalSite⦄ (j : W₀ ⟶ W), S j →
      ∃ (U : TotalSite) (r : W₀ ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
        (V : Etale) (k : relativeCechEtaleLift hS f hf a U V)
        (t : TwistedLiftAm f' h' t' Am eAm W₀ V)
        (s : globalFunctions V.V.obj),
        restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) = t ∧
        PullbackProbe(((ε).comp (Ringed π)).geometric, W₀, V,
          LeftGeneratorAm(π, r, V, U, k), s) =
          ((Sheaf.ringedInverseImage ((ε).comp (Ringed π)).geometric).obj
            UnprimedStructure).obj.map j.op y := by
  let g := ((ε).comp (Ringed π)).geometric
  let A := (sheafCompose J (forget CommRingCat)).obj UnprimedStructure
  obtain ⟨S₁, h₁, gen₁⟩ := relativeCechSquareAugmentation_localGen g (Fsh := A) (U1 := W) y
  have hSheafComm : Presheaf.IsSheaf J (structurePresheaf X.toSchPseudofunctor) := by
    have hRing := structurePresheaf_isSheaf X
    have hType : Presheaf.IsSheaf J
        ((structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat) ⋙
          forget RingCat) :=
      (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget RingCat)).1 hRing
    exact (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).2 hType
  have hs_of_x : ∀ {V0 : Etale}
      (x : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V0)),
      ∃ s : globalFunctions V0.V.obj,
        (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V0) s = x := by
    intro V0 x
    haveI : IsIso (toSheafify J (structurePresheaf X.toSchPseudofunctor)) :=
      isIso_toSheafify J hSheafComm
    exact ⟨((asIso (toSheafify J (structurePresheaf X.toSchPseudofunctor))).inv.app
        (op V0)) x,
      ConcreteCategory.congr_hom
        (Iso.inv_hom_id_app (asIso (toSheafify J
          (structurePresheaf X.toSchPseudofunctor))) (op V0)) x⟩
  have step : ∀ ⦃W₁ : DMTotalSite⦄ ⦃j : W₁ ⟶ W⦄, S₁ j →
      ∃ S₂ ∈ DMTotalTopology W₁, ∀ ⦃W₀ : DMTotalSite⦄ (t : W₀ ⟶ W₁), S₂ t →
        ∃ (U : TotalSite) (r : W₀ ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
          (V : Etale) (k : relativeCechEtaleLift hS f hf a U V)
          (tw : TwistedLiftAm f' h' t' Am eAm W₀ V)
          (s : globalFunctions V.V.obj),
          restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) = tw ∧
          PullbackProbe(g, W₀, V, LeftGeneratorAm(π, r, V, U, k), s) =
            (g.L.obj A).obj.map (t ≫ j).op y := by
    intro W₁ j hj
    obtain ⟨V, x, z, hz⟩ := gen₁ j hj
    obtain ⟨s, hs⟩ := hs_of_x (V0 := V) x
    have hz' : PullbackProbe(g, W₁, V, z, s) = (g.L.obj A).obj.map j.op y := by
      rw [hs]
      exact hz
    obtain ⟨S₂, h₂, gen₂⟩ := commonGenerators_ofModels hX hS f hf a f' h h' comm t' Am eAm b e v V W₁ z
    refine ⟨S₂, h₂, ?_⟩
    intro W₀ t ht
    obtain ⟨U, r, k, tDM, hm, he⟩ := gen₂ t ht
    refine ⟨U, r, V, k, tDM, s, hm, ?_⟩
    let Fprobe := (g.L.map (FunctionProbe(V,s))).hom
    refine (congrArg (Fprobe.app (op W₀)) he).trans ((Fprobe.naturality_apply t.op z).trans ?_)
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact congrArg ((g.L.obj A).obj.map t.op) hz'
  let R : ∀ ⦃W₁ : DMTotalSite⦄ ⦃j : W₁ ⟶ W⦄, S₁ j → Sieve W₁ :=
    fun _ _ hj => (step hj).choose
  refine ⟨Sieve.bind S₁.arrows R, (DMTotalTopology).bind_covering h₁
    (fun _ _ hj => (step hj).choose_spec.1), ?_⟩
  rintro W₀ _ ⟨W₁, t, j, hj, ht, rfl⟩
  exact (step hj).choose_spec.2 t ht

end ArbitrarySource

end HodgeAtoms.Stack

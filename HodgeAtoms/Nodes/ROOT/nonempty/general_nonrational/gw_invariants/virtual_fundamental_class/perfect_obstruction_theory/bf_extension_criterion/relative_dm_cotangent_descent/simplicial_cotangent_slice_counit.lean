module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_face_base_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_cotangent_face_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_slice_counit_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- Along any face, section-pair evaluation of the structure map pulls back
functions by the same map of spaces as total-site restriction. -/
private theorem simplicialFace_functions
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let g := inducedEtaleRingedToposMorphism (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))
    ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj k)).toSchPseudofunctor)
        (f : (SimplicialSpaceEtaleSite.degreeInclusion D k).obj U ⟶
          (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W) (_ : f.hom.right = φ)
        (q : ((sectionPairFunctor (SpaceMap (D.map φ))
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
        (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : globalFunctions W.V.obj,
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((toSheafify (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace (D.obj n)).toSchPseudofunctor)).app (op W) x) =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op
              ((toSheafify (SimplicialSpaceEtaleSite.topology D)
                (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
                  commRingUniverseLift.{0, u + 1})).app
                  (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)) (ULift.up x))) := by
  intro g W U f _ q hq z x
  have he := (sectionPairRingEvaluation (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
    (SpaceMap (D.map φ))
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k))).2 W U q x
  let value := fun l : U.V ⟶ W.V =>
    (toSheafify (etaleTopology (ofAlgSpace (D.obj k)).toSchPseudofunctor)
      (structurePresheaf (ofAlgSpace (D.obj k)).toSchPseudofunctor)).app (op U)
        (globalFunctionsMap l.hom x)
  have hchange : value q.1 = value f.hom.left := congrArg value hq.symm
  have hleft := he.trans hchange
  let η := toSheafify (SimplicialSpaceEtaleSite.topology D)
    (SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1})
  have nat := η.naturality_apply f.op (ULift.up x)
  have hval := simplicialDegreeStructureSheafIso_inv_toSheafify D k U
    (globalFunctionsMap f.hom.left.hom x)
  have hres := congrArg (fun y =>
    (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U) y) nat
  have hright := hval.symm.trans hres
  exact hleft.trans hright

set_option backward.isDefEq.respectTransparency false in
/-- The same slice adjunction works in every cohomological degree. Its counit
is tested at each arrow into the chart using that arrow's face square. -/
@[blueprint "simplicial_cotangent_slice_counit"]
theorem simplicialCotangent_slice_counit
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (d : D ⟶ E)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))]
    (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (hface : ∀ (k : SemiSimplexCategoryᵒᵖ) (φ : k ⟶ n)
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
          (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)))]
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
          (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor)))],
        let dTarget : (ofAlgSpace (D.obj n)).toSchPseudofunctor ⟶
            (ofAlgSpace (E.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
        let dSource : (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶
            (ofAlgSpace (E.obj k)).toSchPseudofunctor := SpaceMap (d.app k)
        let pFace : (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶
            (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
          SpaceMap (D.map φ)
        let qFace : (ofAlgSpace (E.obj k)).toSchPseudofunctor ⟶
            (ofAlgSpace (E.obj n)).toSchPseudofunctor :=
          SpaceMap (E.map φ)
        let rdTarget : Sheaf.RingedToposMorphism
            (structureSheafCommRing (ofAlgSpace (E.obj n)).toSchPseudofunctor)
            (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) :=
          inducedEtaleRingedToposMorphism dTarget
            (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
        let rdSource : Sheaf.RingedToposMorphism
            (structureSheafCommRing (ofAlgSpace (E.obj k)).toSchPseudofunctor)
            (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor) :=
          inducedEtaleRingedToposMorphism dSource
            (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
        let rpFace : Sheaf.RingedToposMorphism
            (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)
            (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor) :=
          inducedEtaleRingedToposMorphism pFace
            (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
        let rqFace : Sheaf.RingedToposMorphism
            (structureSheafCommRing (ofAlgSpace (E.obj n)).toSchPseudofunctor)
            (structureSheafCommRing (ofAlgSpace (E.obj k)).toSchPseudofunctor) :=
          inducedEtaleRingedToposMorphism qFace
            (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
        (CategoryTheory.Limits.PreservesFiniteLimits
            (modulePullback
              (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)
              (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor)
              rpFace) ∧
          CategoryTheory.Limits.PreservesFiniteColimits
            (modulePullback
              (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)
              (structureSheafCommRing (ofAlgSpace (D.obj k)).toSchPseudofunctor)
              rpFace)) ∧
          ∀ (_δ : Sheaf.RingedToposMorphism.Iso (rdTarget.comp rpFace) (rqFace.comp rdSource)),
            IsIso (ringedToposCotangentBaseChange.{u + 1} rdTarget rdSource rqFace rpFace _δ)) :
      let ι := SimplicialSpaceEtaleSite.degreeInclusion D n
      let J := (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let K := (SimplicialSpaceEtaleSite.topology D).over (ι.obj V)
      let R := (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
      let j := Over.post (X := V) ι
      ∃ hc : j.IsContinuous J K,
        letI := hc
        let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
          ⟨Functor.whiskerLeft (Over.forget V).op
            (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
        let ρ := SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
          ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
        ∃ (p : RingedToposMorphism R S) (a : CategoryTheory.Adjunction (modulePullback R S p) ρ),
          ∀ i : ℤ, IsIso (a.counit.app
            (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
              (ringedToposCotangentComplex.{u + 1} (Ringed d))).over (ι.obj V))) := by
  have : (SimplicialSpaceEtaleSite.degreeInclusion D n).IsContinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
  have hc := Stacks.CategoryTheory.Functor.isContinuous_overPost
    (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (SimplicialSpaceEtaleSite.topology D)
    (SimplicialSpaceEtaleSite.degreeInclusion D n) V
  obtain ⟨p, adj, hcomponent⟩ := simplicialSlice_counit_component D n V hc
  refine ⟨hc, p, adj, fun i => ?_⟩
  let M := (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
    (ringedToposCotangentComplex.{u + 1} (Ringed d))
  apply Stacks.SheafOfModules.isIso_of_isIso_val_app
  intro T
  apply hcomponent M T.unop
  let k := T.unop.left.obj.right
  let φ : k ⟶ n := T.unop.hom.hom.right
  let B := fun j => structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor
  let := derivedSheafLocallySmall (ringCatSheaf (B n))
  let hn : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (B n))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let := derivedSheafLocallySmall (ringCatSheaf (B k))
  let hk : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (B k))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  -- The comparison is selected before using the base-change hypothesis.
  obtain ⟨δ, αn, αk, hs, ht, ha⟩ := simplicialFace_baseRing d φ
  obtain ⟨⟨hlim, hcolim⟩, hbc⟩ := @hface k φ hn hk
  have hiso := hbc δ
  rw [ringedToposCotangentBaseChange_def] at hiso
  let dn := inducedEtaleRingedToposMorphism (SpaceMap (d.app n))
    (algebraicSpace_isDeligneMumford (E.obj n)) (algebraicSpace_isDeligneMumford (D.obj n))
  let dk := inducedEtaleRingedToposMorphism (SpaceMap (d.app k))
    (algebraicSpace_isDeligneMumford (E.obj k)) (algebraicSpace_isDeligneMumford (D.obj k))
  let g := inducedEtaleRingedToposMorphism (SpaceMap (D.map φ))
    (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))
  let h := inducedEtaleRingedToposMorphism (SpaceMap (E.map φ))
    (algebraicSpace_isDeligneMumford (E.obj n)) (algebraicSpace_isDeligneMumford (E.obj k))
  let base := RingedToposMorphism.squareBaseRingMap dn dk h g δ
  have hf := simplicialFace_functions (D := D) φ
  have trans := simplicialCotangent_faceTransition (D := D) φ
    (R := SimplicialSpaceEtaleSite.structureSheaf E) (Ringed d)
    (An := (ringedInverseImage dn.geometric).obj
      (structureSheafCommRing (ofAlgSpace (E.obj n)).toSchPseudofunctor))
    (Ak := (ringedInverseImage dk.geometric).obj
      (structureSheafCommRing (ofAlgSpace (E.obj k)).toSchPseudofunctor))
    dn.structureMap dk.structureMap i
  have matched := trans base.1 base.2 αn αk hs ht ha hf
  have result := matched hlim hcolim hiso
  exact result

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImageAdjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import StacksFrontier.CategoryTheory.Monoidal.PullbackComparisonDevissage
import StacksFrontier.CategoryTheory.Monoidal.ProjectionFormulaDualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_tensor_bifunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import StacksFrontier.Homology.QuasiIsoColimit
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_flat_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit_iso_of_qc_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_pushforward_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_iso

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf (canonicalProjectionMorphism moduleDirectImage)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped CategoryTheory HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe u w v₁ v₂

namespace Stack


end Stack

private theorem shiftHomologyNonemptyIso {C' : Type (u + 2)} [Category.{u + 1} C'] [Abelian C']
    [HasDerivedCategory.{u + 1} C'] (i m : ℤ) (Y : DerivedCategory C') :
    Nonempty (((DerivedCategory.homologyFunctor C' i).obj (Y⟦m⟧)) ≅
      ((DerivedCategory.homologyFunctor C' (i + m)).obj Y)) := by
  refine ⟨?_⟩
  calc ((DerivedCategory.homologyFunctor C' i).obj (Y⟦m⟧))
      ≅ (((DerivedCategory.homologyFunctor C' 0).shift i).obj (Y⟦m⟧)) :=
        (eqToIso (DerivedCategory.shift_homologyFunctor C' i).symm).app _
    _ ≅ (DerivedCategory.homologyFunctor C' 0).obj ((Y⟦m⟧)⟦i⟧) :=
        (((DerivedCategory.homologyFunctor C' 0).isoShift i).app (Y⟦m⟧)).symm
    _ ≅ (DerivedCategory.homologyFunctor C' 0).obj (Y⟦m + i⟧) :=
        (DerivedCategory.homologyFunctor C' 0).mapIso (CategoryTheory.shiftAdd Y m i).symm
    _ ≅ ((DerivedCategory.homologyFunctor C' (m + i)).obj Y) :=
        ((DerivedCategory.homologyFunctor C' 0).isoShift (m + i)).app Y ≪≫
          (eqToIso (DerivedCategory.shift_homologyFunctor C' (m + i))).app Y
    _ ≅ ((DerivedCategory.homologyFunctor C' (i + m)).obj Y) :=
        eqToIso (by rw [add_comm i m])

private theorem homologyUniqNonemptyIso {C' : Type (u + 2)} [Category.{u + 1} C'] [Abelian C']
    (i1 : HasDerivedCategory.{v₁} C') (i2 : HasDerivedCategory.{v₂} C')
    (Y : @DerivedCategory.{v₁} C' _ _ i1) (n : ℤ) :
    Nonempty ((@DerivedCategory.homologyFunctor C' _ _ i2 n).obj
      ((Localization.uniq (@DerivedCategory.Q C' _ _ i1) (@DerivedCategory.Q C' _ _ i2)
        (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).functor.obj Y) ≅
      (@DerivedCategory.homologyFunctor C' _ _ i1 n).obj Y) := by
  obtain ⟨P, ⟨e⟩⟩ := (Localization.essSurj (@DerivedCategory.Q C' _ _ i1)
    (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).mem_essImage Y
  refine ⟨?_⟩
  calc (@DerivedCategory.homologyFunctor C' _ _ i2 n).obj
        ((Localization.uniq (@DerivedCategory.Q C' _ _ i1) (@DerivedCategory.Q C' _ _ i2)
          (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).functor.obj Y)
      ≅ (@DerivedCategory.homologyFunctor C' _ _ i2 n).obj
        ((Localization.uniq (@DerivedCategory.Q C' _ _ i1) (@DerivedCategory.Q C' _ _ i2)
          (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).functor.obj
          ((@DerivedCategory.Q C' _ _ i1).obj P)) :=
        (@DerivedCategory.homologyFunctor C' _ _ i2 n).mapIso
          ((Localization.uniq (@DerivedCategory.Q C' _ _ i1) (@DerivedCategory.Q C' _ _ i2)
            (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).functor.mapIso e.symm)
    _ ≅ (@DerivedCategory.homologyFunctor C' _ _ i2 n).obj ((@DerivedCategory.Q C' _ _ i2).obj P) :=
        (@DerivedCategory.homologyFunctor C' _ _ i2 n).mapIso
          ((Localization.compUniqFunctor (@DerivedCategory.Q C' _ _ i1)
            (@DerivedCategory.Q C' _ _ i2)
            (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).app P)
    _ ≅ (HomologicalComplex.homologyFunctor C' (ComplexShape.up ℤ) n).obj P :=
        (@DerivedCategory.homologyFunctorFactors C' _ _ i2 n).app P
    _ ≅ (@DerivedCategory.homologyFunctor C' _ _ i1 n).obj ((@DerivedCategory.Q C' _ _ i1).obj P) :=
        ((@DerivedCategory.homologyFunctorFactors C' _ _ i1 n).app P).symm
    _ ≅ (@DerivedCategory.homologyFunctor C' _ _ i1 n).obj Y :=
        (@DerivedCategory.homologyFunctor C' _ _ i1 n).mapIso e


private theorem homology_single_shift_mem {C' : Type (u + 2)} [Category.{u + 1} C'] [Abelian C']
    [HasDerivedCategory.{u + 1} C'] [Limits.HasZeroObject C'] (P : ObjectProperty C')
    [P.IsClosedUnderIsomorphisms]
    (h0 : ∀ Z : C', CategoryTheory.Limits.IsZero Z → P Z) (M : C') (hM : P M) (m i : ℤ) :
    P ((DerivedCategory.homologyFunctor C' i).obj
      (((DerivedCategory.singleFunctor C' 0).obj M)⟦m⟧)) := by
  by_cases hi : i + m = 0
  · have eiso : ((DerivedCategory.homologyFunctor C' i).obj
        (((DerivedCategory.singleFunctor C' 0).obj M)⟦m⟧)) ≅ M := by
      calc ((DerivedCategory.homologyFunctor C' i).obj
            (((DerivedCategory.singleFunctor C' 0).obj M)⟦m⟧))
          ≅ ((DerivedCategory.homologyFunctor C' (i + m)).obj
              ((DerivedCategory.singleFunctor C' 0).obj M)) :=
            (shiftHomologyNonemptyIso i m _).some
        _ ≅ ((DerivedCategory.homologyFunctor C' 0).obj
              ((DerivedCategory.singleFunctor C' 0).obj M)) :=
            eqToIso (by rw [hi])
        _ ≅ (((HomologicalComplex.single C' (ComplexShape.up ℤ) 0).obj M).homology 0) :=
            (DerivedCategory.homologyFunctorFactors C' 0).app _
        _ ≅ M := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M
    exact P.prop_of_iso eiso.symm hM
  · have hz : CategoryTheory.Limits.IsZero (((DerivedCategory.homologyFunctor C' i).obj
        (((DerivedCategory.singleFunctor C' 0).obj M)⟦m⟧))) := by
      obtain ⟨e1⟩ := shiftHomologyNonemptyIso i m ((DerivedCategory.singleFunctor C' 0).obj M)
      have hz1 : CategoryTheory.Limits.IsZero (((DerivedCategory.homologyFunctor C' (i + m)).obj
          ((DerivedCategory.singleFunctor C' 0).obj M))) := by
        have hz2 : CategoryTheory.Limits.IsZero
            (((HomologicalComplex.single C' (ComplexShape.up ℤ) 0).obj M).homology (i + m)) := by
          apply HomologicalComplex.ExactAt.isZero_homology
          show (((HomologicalComplex.single C' (ComplexShape.up ℤ) 0).obj M).sc (i + m)).Exact
          apply CategoryTheory.ShortComplex.exact_of_isZero_X₂
          show CategoryTheory.Limits.IsZero
            (((HomologicalComplex.single C' (ComplexShape.up ℤ) 0).obj M).X (i + m))
          simp [HomologicalComplex.single, hi]
          exact CategoryTheory.Limits.isZero_zero C'
        exact hz2.of_iso ((DerivedCategory.homologyFunctorFactors C' (i + m)).app _)
      exact hz1.of_iso e1
    exact P.prop_of_iso (hz.isoZero).symm (h0 _ (CategoryTheory.Limits.isZero_zero C'))

private theorem gammaTransportIso {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [(Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive]
    [(Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).Additive]
    (E_Z : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
      _ _ (HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory X))
    (K_Z : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1))
      _ _ (HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory S))
    (E0c : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))
      _ _ (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X))
    (K0c : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))
      _ _ (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
    [(Sheaf.ringedToposTotalLeftPullback
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).Monoidal]
    [(Sheaf.ringedToposTotalLeftPullback
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).Monoidal]
    (isoLE : (Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).obj E_Z ≅ E0c)
    (isoLS : (Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).obj K_Z ≅ K0c)
    (hγZ : IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).val
        E_Z K_Z))
    (hb : IsIso
      ((HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiDerivedDirectImageComparison f).app
        E_Z))
    (hb2 : IsIso
      ((HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiDerivedDirectImageComparison f).app
        (E_Z ⊗ (Sheaf.ringedToposTotalLeftPullback _ _
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj
            K_Z)))
    (hproj :
      (Sheaf.ringedToposTotalLeftPullback _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).map
          ((CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
            (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).val
            E_Z K_Z) ≫
        (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiDerivedDirectImageComparison f).app
          (E_Z ⊗ (Sheaf.ringedToposTotalLeftPullback _ _
            (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj
              K_Z) ≫
          (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).map
            ((Functor.Monoidal.μIso (Sheaf.ringedToposTotalLeftPullback _ _
                (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)) E_Z
                ((Sheaf.ringedToposTotalLeftPullback _ _
                  (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj
                    K_Z)).inv ≫
              tensorHom (𝟙 _)
                ((HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiDerivedPullbackComparison f).hom.app
                  K_Z)) =
        (Functor.Monoidal.μIso (Sheaf.ringedToposTotalLeftPullback _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S))
            ((unboundedTotalDirectImage
              (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj
                E_Z) K_Z).inv ≫
          tensorHom
            ((HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiDerivedDirectImageComparison f).app
              E_Z) (𝟙 _) ≫
            (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
              (inducedEtaleRingedToposMorphism (schemeStackMap f)
                (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
                (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).val
              ((Sheaf.ringedToposTotalLeftPullback _ _
                (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).obj E_Z)
              ((Sheaf.ringedToposTotalLeftPullback _ _
                (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).obj K_Z)) :
    IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap f)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).val E0c K0c) := by
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :=
    HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory S
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
    HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory X
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) :=
    HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) :=
    HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X
  haveI := hγZ
  haveI := hb
  haveI := hb2
  have h1 : IsIso ((Sheaf.ringedToposTotalLeftPullback _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).map
        ((CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).val
          E_Z K_Z) ≫
      (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiDerivedDirectImageComparison f).app
        (E_Z ⊗ (Sheaf.ringedToposTotalLeftPullback _ _
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj
            K_Z) ≫
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).map
          ((Functor.Monoidal.μIso (Sheaf.ringedToposTotalLeftPullback _ _
              (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)) E_Z
              ((Sheaf.ringedToposTotalLeftPullback _ _
                (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj
                  K_Z)).inv ≫
            tensorHom (𝟙 _)
              ((HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiDerivedPullbackComparison f).hom.app
                K_Z))) := by
    infer_instance
  have h2 := hproj ▸ h1
  rw [CategoryTheory.isIso_comp_left_iff, CategoryTheory.isIso_comp_left_iff] at h2
  haveI hγEiso1 := h2
  have hnatE := (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).property.2.1 isoLE.hom
    ((Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).obj K_Z)
  have hnatK := (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).property.2.2 E0c isoLS.hom
  have h3 : IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap f)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).val E0c
      ((Sheaf.ringedToposTotalLeftPullback _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).obj K_Z)) := by
    have h4 : IsIso (tensorHom ((unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).map isoLE.hom) (𝟙 _) ≫
        (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).val E0c
          ((Sheaf.ringedToposTotalLeftPullback _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).obj K_Z)) := by
      rw [← hnatE]
      infer_instance
    rwa [CategoryTheory.isIso_comp_left_iff] at h4
  have h5 : IsIso (tensorHom (𝟙 _) isoLS.hom ≫
      (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).val E0c K0c) := by
    rw [← hnatK]
    haveI := h3
    infer_instance
  rwa [CategoryTheory.isIso_comp_left_iff] at h5



private theorem uniqFunctorObjIsoOfEq {C' : Type (u + 2)} [Category.{u + 1} C'] [Abelian C']
    (i1 i2 : HasDerivedCategory.{v₁} C') (h : i1 = i2)
    (Y : @DerivedCategory.{v₁} C' _ _ i1) :
    Nonempty ((Localization.uniq (@DerivedCategory.Q C' _ _ i1) (@DerivedCategory.Q C' _ _ i2)
      (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).functor.obj Y ≅ h ▸ Y) := by
  subst h
  let hess := (Localization.essSurj (@DerivedCategory.Q C' _ _ i1)
    (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).mem_essImage Y
  let P := Classical.choose hess
  let e := Classical.choice (Classical.choose_spec hess)
  refine ⟨?_⟩
  calc (Localization.uniq (@DerivedCategory.Q C' _ _ i1) (@DerivedCategory.Q C' _ _ i1)
        (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))).functor.obj Y
      ≅ (Localization.uniq _ _ _).functor.obj ((@DerivedCategory.Q C' _ _ i1).obj P) :=
        (Localization.uniq _ _ _).functor.mapIso e.symm
    _ ≅ (@DerivedCategory.Q C' _ _ i1).obj P :=
        (Localization.compUniqFunctor _ _ _).app P
    _ ≅ Y := e

private theorem gammaInstanceTransport {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hX : IsDeligneMumford (schemeStack X)) (hS : IsDeligneMumford (schemeStack S))
    (E0 : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) _ _
      ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
    (K0 : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) _ _
      ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)))) :
    IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).val E0 K0) ↔
      IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).val
        ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj E0)
        ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0)) := by
  have hE0iso : (Localization.uniq
        (@DerivedCategory.Q _ _ _
          ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
        (@DerivedCategory.Q _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X))
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj E0 ≅ E0 := (uniqFunctorObjIsoOfEq _ _ rfl E0).some
  have hK0iso : (Localization.uniq
        (@DerivedCategory.Q _ _ _
          ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
        (@DerivedCategory.Q _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0 ≅ K0 := (uniqFunctorObjIsoOfEq _ _ rfl K0).some
  have hnatE := (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).property.2.1 hE0iso.hom ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0)
  have hnatK := (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).property.2.2 E0 hK0iso.hom
  constructor
  · intro h
    haveI := h
    have h4 : IsIso (tensorHom (𝟙 _) hK0iso.inv ≫
        (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).val E0 ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0)) := by
      have hnatK' := (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).property.2.2 E0 hK0iso.inv
      rw [← hnatK']
      infer_instance
    rw [CategoryTheory.isIso_comp_left_iff] at h4
    haveI := h4
    have h5 : IsIso (tensorHom ((unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).map hE0iso.inv) (𝟙 _) ≫
        (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).val ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj E0) ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0)) := by
      have hnatE' := (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).property.2.1 hE0iso.inv ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0)
      rw [← hnatE']
      infer_instance
    rwa [CategoryTheory.isIso_comp_left_iff] at h5
  · intro h
    haveI := h
    have h4 : IsIso (tensorHom ((unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).map hE0iso.hom) (𝟙 _) ≫
        (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).val E0 ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0)) := by
      rw [← hnatE]
      infer_instance
    rw [CategoryTheory.isIso_comp_left_iff] at h4
    haveI := h4
    have h5 : IsIso (tensorHom (𝟙 _) hK0iso.hom ≫
        (CategoryTheory.Sheaf.canonicalProjectionMorphism _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).val E0 K0) := by
      rw [← hnatK]
      infer_instance
    rw [CategoryTheory.isIso_comp_left_iff] at h5
    exact h5


private theorem qcSourceTarget {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hX : IsDeligneMumford (schemeStack X)) (hS : IsDeligneMumford (schemeStack S))
    (E0 : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) _ _
      ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
    (K0 : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) _ _
      ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
    (eRing : @DerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf (schemeStack S).toSchPseudofunctor)) _ _
        (HasDerivedCategory.standard _) ≌
      @DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) _ _
        (HasDerivedCategory.standard _))
    (hqcRing : ∀ E : @DerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf (schemeStack S).toSchPseudofunctor)) _ _
        (HasDerivedCategory.standard _),
      qcDerivedSubcategory (schemeStack S).toSchPseudofunctor E ↔
        ∀ i, SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
          (((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i)).obj
            (eRing.functor.obj E)))
    (htensorS : ∀ A B : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S),
      (∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S) i)).obj A)) →
      (∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S) i)).obj B)) →
      ∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S) i)).obj (A ⊗ B)))
    (htensorX : ∀ A B : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X),
      (∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X) i)).obj A)) →
      (∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X) i)).obj B)) →
      ∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X) i)).obj (A ⊗ B)))
    (hpushE : ∀ A : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X),
      (∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X) i)).obj A)) →
      ∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S) i)).obj
          ((unboundedTotalDirectImage
            (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).obj A)))
    (hpullE : ∀ K : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S),
      (∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S) i)).obj K)) →
      ∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X) i)).obj
          ((Sheaf.ringedToposTotalLeftPullback _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).obj K)))
    (hE0c_qc : ∀ i, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
      (((@DerivedCategory.homologyFunctor _ _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X) i)).obj
        ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj E0)))
    (hK0c_qc : ∀ i, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
      (((@DerivedCategory.homologyFunctor _ _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S) i)).obj
        ((Localization.uniq
          (@DerivedCategory.Q _ _ _
            ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
          (@DerivedCategory.Q _ _ _
            (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0))) :
    qcDerivedSubcategory (schemeStack S).toSchPseudofunctor
        (((Localization.uniq
            (@DerivedCategory.Q _ _ _
              ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
                (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).trans eRing.symm).functor.obj
          (((unboundedTotalDirectImage
            (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).obj E0) ⊗ K0)) ∧
      qcDerivedSubcategory (schemeStack S).toSchPseudofunctor
        (((Localization.uniq
            (@DerivedCategory.Q _ _ _
              ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
                (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).trans eRing.symm).functor.obj
          ((unboundedTotalDirectImage
            (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).obj
            (E0 ⊗ (Sheaf.ringedToposTotalLeftPullback _ _
              (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).obj K0))) := by
  have hE0iso : (Localization.uniq
        (@DerivedCategory.Q _ _ _
          ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
        (@DerivedCategory.Q _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X))
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj E0 ≅ E0 :=
    (uniqFunctorObjIsoOfEq _ _ rfl E0).some
  have hK0iso : (Localization.uniq
        (@DerivedCategory.Q _ _ _
          ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
        (@DerivedCategory.Q _ _ _
          (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S))
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).functor.obj K0 ≅ K0 :=
    (uniqFunctorObjIsoOfEq _ _ rfl K0).some
  have hqcC_of_qcB : ∀ Y : @DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) _ _
        ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))),
      (∀ i, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
        (((@DerivedCategory.homologyFunctor _ _ _
          ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))) i)).obj Y)) →
      qcDerivedSubcategory (schemeStack S).toSchPseudofunctor
        (((Localization.uniq
            (@DerivedCategory.Q _ _ _
              ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
                (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).trans eRing.symm).functor.obj
          Y) := by
    intro Y hY
    rw [hqcRing]
    intro i
    have hchain : (((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i)).obj
        (eRing.functor.obj
          (((Localization.uniq
              (@DerivedCategory.Q _ _ _
                ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
                  (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
              (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
              (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).trans eRing.symm).functor.obj
            Y))) ≅
        (((@DerivedCategory.homologyFunctor _ _ _
          ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))) i)).obj Y) :=
      ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso
        (eRing.counitIso.app _)) ≪≫
        (homologyUniqNonemptyIso _ (HasDerivedCategory.standard _) Y i).some
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))).prop_of_iso
      hchain.symm (hY i)
  constructor
  · apply hqcC_of_qcB
    intro i
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))).prop_of_iso
      (((@DerivedCategory.homologyFunctor _ _ _
        ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))) i)).mapIso
        ((CategoryTheory.MonoidalCategory.whiskerRightIso
          ((unboundedTotalDirectImage
            (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).mapIso hE0iso) _) ≪≫
          (CategoryTheory.MonoidalCategory.whiskerLeftIso _ hK0iso)))
      (htensorS _ _ (hpushE _ hE0c_qc) hK0c_qc i)
  · apply hqcC_of_qcB
    intro i
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))).prop_of_iso
      (((@DerivedCategory.homologyFunctor _ _ _
        ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))) i)).mapIso
        ((unboundedTotalDirectImage
          (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).mapIso
          ((CategoryTheory.MonoidalCategory.whiskerRightIso hE0iso _) ≪≫
            (CategoryTheory.MonoidalCategory.whiskerLeftIso _
              ((Sheaf.ringedToposTotalLeftPullback _ _
                (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).mapIso hK0iso)))))
      (hpushE _ (htensorX _ _ hE0c_qc (hpullE _ hK0c_qc)) i)

/-- For a proper flat finitely presented morphism of quasi-compact quasi-separated schemes,
the canonical projection morphism is an isomorphism in the target's `D_qc` for a shifted
quasi-coherent module and a bounded-above complex with quasi-coherent cohomology.

The map is formed on the small étale sites. The localization comparison and the change of
scalars along the structure-sheaf isomorphism identify its target category with the ambient
derived category of `qcDerivedSubcategory`. -/
theorem schemeLineProjectionFormula_of_isQuasicoherent
    {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    let R := structureSheafCommRing (schemeStack S).toSchPseudofunctor
    let T := structureSheafCommRing (schemeStack X).toSchPseudofunctor
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let B := SheafOfModules.{u + 1} (ringCatSheaf R)
    let A := SheafOfModules.{u + 1} (ringCatSheaf T)
    let W := HomologicalComplex.quasiIso B (ComplexShape.up ℤ)
    let Q := @DerivedCategory.Q B _ _ (HasDerivedCategory.standard B)
    letI : LocallySmall.{u + 1} _ := derivedSheafLocallySmall (ringCatSheaf R)
    letI : LocallySmall.{u + 1} _ := derivedSheafLocallySmall (ringCatSheaf T)
    letI : HasDerivedCategory.{u + 1} B := W.hasLocalizationOfLocallySmall Q
    letI : HasDerivedCategory.{u + 1} A :=
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
    letI := Classical.choose (Sheaf.moduleDirectImageAdjunction R T φ)
    letI : (moduleDirectImage φ).Additive := _root_.Child1 φ
    let eSize := Localization.uniq (DerivedCategory.Q (C := B)) Q W
    let comparison := structureSheafDerivedModuleEquivalence (schemeStack S) hS
    let eRing := Classical.choose (Classical.choose_spec (Classical.choose_spec comparison))
    let e := eSize.trans eRing.symm
    let C := SheafOfModules.{u + 1} (structureSheaf (schemeStack S).toSchPseudofunctor)
    letI : HasDerivedCategory C := HasDerivedCategory.standard C
    let qc := qcDerivedSubcategory (schemeStack S).toSchPseudofunctor
    let isIsoInQc {U V : DerivedCategory B} (g : U ⟶ V) :=
      ∃ (hU : qc (e.functor.obj U)) (hV : qc (e.functor.obj V)),
        IsIso (ObjectProperty.homMk
          (X := ⟨e.functor.obj U, hU⟩) (Y := ⟨e.functor.obj V, hV⟩) (e.functor.map g))
    let HModules := SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)
    let toComm := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison (schemeStack X)).hom
    ∀ (H : HModules),
      SheafOfModules.isQuasicoherent
        (structureSheaf (schemeStack X).toSchPseudofunctor) H →
      ∀ (m : ℤ) (K : qc.FullSubcategory), (∃ n : ℤ, K.obj.IsLE n) →
        isIsoInQc ((canonicalProjectionMorphism R T φ).val
          (((DerivedCategory.singleFunctor A 0).obj (toComm.obj H))⟦m⟧) (e.inverse.obj K.obj)) := by
  intro R T hX hS φ B A W Q eSize comparison eRing e C qc isIsoInQc HModules toComm H hHqc m K hbdd
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  letI := derivedSheafLocallySmall (ringCatSheaf T)
  letI : HasDerivedCategory.{u + 1} B := W.hasLocalizationOfLocallySmall Q
  letI : HasDerivedCategory.{u + 1} A :=
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
      (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
  letI := Classical.choose (Sheaf.moduleDirectImageAdjunction R T φ)
  letI : (moduleDirectImage φ).Additive := _root_.Child1 φ
  letI : HasDerivedCategory C := HasDerivedCategory.standard C
  have hγdef := (canonicalProjectionMorphism R T φ).property.1
  let E0 := (((DerivedCategory.singleFunctor A 0).obj (toComm.obj H))⟦m⟧)
  let K0 := e.inverse.obj K.obj
  let γloc := (canonicalProjectionMorphism R T φ).val E0 K0
  -- comparison instances, as in scheme_operations_compatibility
  letI : HasDerivedCategory.{u + 1} B :=
    HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory S
  letI : HasDerivedCategory.{u + 1} A :=
    HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory X
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
    HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory X
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :=
    HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory S
  letI : (Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).Braided :=
    CategoryTheory.Sheaf.pullback_symmetric_monoidal.{u + 1} _ _ _
  letI : (Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).Braided :=
    CategoryTheory.Sheaf.pullback_symmetric_monoidal.{u + 1} _ _ _
  -- homology transports across derived-category instances
  obtain ⟨hTrans, hQCOps, hMateIso, hPullMonoidal, hAdjCompat, hProjCompat⟩ :=
    HodgeAtoms.SchemeEtaleZariski.schemeOperationsCompatibility f
  obtain ⟨eZX, eEX, -, -, hZXqc, hEXqc, ⟨hθX⟩⟩ := hTrans X
  obtain ⟨eZS, eES, -, -, hZSqc, hESqc, ⟨hθS⟩⟩ := hTrans S
  let uniqB : @DerivedCategory.{u + 1} B _ _ (W.hasLocalizationOfLocallySmall Q) ≌
      @DerivedCategory.{u + 1} B _ _ (inferInstance : HasDerivedCategory.{u + 1} B) :=
    Localization.uniq (@DerivedCategory.Q B _ _ (W.hasLocalizationOfLocallySmall Q))
      (@DerivedCategory.Q B _ _ (inferInstance : HasDerivedCategory.{u + 1} B)) W
  let uniqA : @DerivedCategory.{u + 1} A _ _
      ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))) ≌
      @DerivedCategory.{u + 1} A _ _ (inferInstance : HasDerivedCategory.{u + 1} A) :=
    Localization.uniq
      (@DerivedCategory.Q A _ _
        ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
          (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))))
      (@DerivedCategory.Q A _ _ (inferInstance : HasDerivedCategory.{u + 1} A))
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  let E0c : DerivedCategory A := uniqA.functor.obj E0
  let K0c : DerivedCategory B := uniqB.functor.obj K0
  have hinstB : (inferInstance : HasDerivedCategory.{u + 1} B) =
      W.hasLocalizationOfLocallySmall Q := rfl
  have hinstA : (inferInstance : HasDerivedCategory.{u + 1} A) =
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A)) := rfl
  -- Coefficient qc facts: the quasi-coherent module object and `K0c` have qc homology.
  have htoComm_qc : SheafOfModules.isQuasicoherent (ringCatSheaf T) (toComm.obj H) :=
    HodgeAtoms.Stack.isQuasicoherent_restrictScalars_of_iso
      (structureSheafComparison (schemeStack X)) hHqc
  have hE0hom : ∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf T)
      ((DerivedCategory.homologyFunctor A i).obj E0) := by
    intro i
    exact homology_single_shift_mem (SheafOfModules.isQuasicoherent (ringCatSheaf T))
      (fun Z hZ => HodgeAtoms.Stack.isQuasicoherent_of_zero_object Z hZ)
      (toComm.obj H) htoComm_qc m i
  have hE0c_qc : ∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf T)
      ((DerivedCategory.homologyFunctor A i).obj E0c) := by
    intro i
    obtain ⟨e1⟩ := homologyUniqNonemptyIso
      ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A)))
      (inferInstance : HasDerivedCategory.{u + 1} A) E0 i
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf T)).prop_of_iso e1.symm (hE0hom i)
  obtain ⟨hfunRing, hqcRing⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec comparison))
  have hK0homLoc : ∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf R)
      ((DerivedCategory.homologyFunctor B i).obj K0) := by
    intro i
    obtain ⟨e1⟩ := homologyUniqNonemptyIso (W.hasLocalizationOfLocallySmall Q)
      (HasDerivedCategory.standard B) K0 i
    refine (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso e1 ?_
    have hK0eq : eSize.functor.obj K0 ≅ eRing.functor.obj K.obj :=
      eSize.counitIso.app (eRing.functor.obj K.obj)
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
      ((@DerivedCategory.homologyFunctor B _ _ (HasDerivedCategory.standard B) i).mapIso hK0eq).symm
      ((hqcRing K.obj).1 K.property i)
  have hK0c_qc : ∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf R)
      ((DerivedCategory.homologyFunctor B i).obj K0c) := by
    intro i
    obtain ⟨e1⟩ := homologyUniqNonemptyIso (W.hasLocalizationOfLocallySmall Q)
      (inferInstance : HasDerivedCategory.{u + 1} B) K0 i
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso e1.symm (hK0homLoc i)
  -- Zariski preimages of `E0c` and `K0c` under change of topology.
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (structureSheaf (schemeStack X).toSchPseudofunctor)) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (structureSheaf (schemeStack S).toSchPseudofunctor)) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedStructureSheaf.{u, u + 1} X)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedStructureSheaf.{u, u + 1} S)) :=
    HasDerivedCategory.standard _
  let adjX := HodgeAtoms.SchemeEtaleZariski.etaleZariskiDerivedAdjunction X
  let adjS := HodgeAtoms.SchemeEtaleZariski.etaleZariskiDerivedAdjunction S
  let W0x : DerivedCategory
      (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)) :=
    eEX.inverse.obj E0c
  have hW0x_qc : qcDerivedSubcategory (schemeStack X).toSchPseudofunctor W0x := by
    apply (hEXqc W0x).2
    intro i
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf T)).prop_of_iso
      ((DerivedCategory.homologyFunctor A i).mapIso (eEX.counitIso.app E0c).symm) (hE0c_qc i)
  let MZ0x := adjX.2.1.obj W0x
  have hMZ0x_qc : ∀ i, SheafOfModules.isQuasicoherent
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj MZ0x) :=
    HodgeAtoms.SchemeEtaleZariski.etaleZariskiDerivedPushforwardQc X W0x hW0x_qc
  let E_Z : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
    eZX.functor.obj MZ0x
  have hE_Z_qc : ∀ i, SheafOfModules.isQuasicoherent
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((DerivedCategory.homologyFunctor _ i).obj E_Z) :=
    (hZXqc MZ0x).1 hMZ0x_qc
  have hcounitX : IsIso (adjX.2.2.counit.app W0x) :=
    HodgeAtoms.SchemeEtaleZariski.etaleZariskiDerivedCounitIsoOfQcImage X W0x hW0x_qc hMZ0x_qc
  let isoLE : (Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).obj E_Z ≅ E0c :=
    (hθX.app MZ0x).symm ≪≫ eEX.functor.mapIso (asIso (adjX.2.2.counit.app W0x)) ≪≫
      eEX.counitIso.app E0c
  let W0s : DerivedCategory
      (SheafOfModules.{u + 1} (structureSheaf (schemeStack S).toSchPseudofunctor)) :=
    eES.inverse.obj K0c
  have hW0s_qc : qcDerivedSubcategory (schemeStack S).toSchPseudofunctor W0s := by
    apply (hESqc W0s).2
    intro i
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
      ((DerivedCategory.homologyFunctor B i).mapIso (eES.counitIso.app K0c).symm) (hK0c_qc i)
  let MZ0s := adjS.2.1.obj W0s
  have hMZ0s_qc : ∀ i, SheafOfModules.isQuasicoherent
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedStructureSheaf.{u, u + 1} S)
      ((DerivedCategory.homologyFunctor _ i).obj MZ0s) :=
    HodgeAtoms.SchemeEtaleZariski.etaleZariskiDerivedPushforwardQc S W0s hW0s_qc
  let K_Z : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :=
    eZS.functor.obj MZ0s
  have hK_Z_qc : ∀ i, SheafOfModules.isQuasicoherent
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
      ((DerivedCategory.homologyFunctor _ i).obj K_Z) :=
    (hZSqc MZ0s).1 hMZ0s_qc
  have hcounitS : IsIso (adjS.2.2.counit.app W0s) :=
    HodgeAtoms.SchemeEtaleZariski.etaleZariskiDerivedCounitIsoOfQcImage S W0s hW0s_qc hMZ0s_qc
  let isoLS : (Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism S)).obj K_Z ≅ K0c :=
    (hθS.app MZ0s).symm ≪≫ eES.functor.mapIso (asIso (adjS.2.2.counit.app W0s)) ≪≫
      eES.counitIso.app K0c
  have hγZiso : IsIso ((canonicalProjectionMorphism
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f)).val E_Z K_Z) :=
    HodgeAtoms.SchemeEtaleZariski.zariskiCanonicalProjectionIsIso f E_Z K_Z hE_Z_qc hK_Z_qc
  obtain ⟨hQCT, hQpullZ, hQpullE, hQpushZ, hQpushE⟩ := hQCOps
  have hγcomp : IsIso ((canonicalProjectionMorphism R T φ).val E0c K0c) :=
    gammaTransportIso f E_Z K_Z E0c K0c isoLE isoLS hγZiso
      (hMateIso E_Z hE_Z_qc)
      (hMateIso _ ((hQCT X).2.2.1 E_Z _ hE_Z_qc (hQpullZ K_Z hK_Z_qc)))
      (hProjCompat E_Z K_Z)
  have hγtransport : IsIso γloc ↔
      IsIso ((canonicalProjectionMorphism R T φ).val E0c K0c) :=
    gammaInstanceTransport f hX hS E0 K0
  have hγiso : IsIso γloc := hγtransport.2 hγcomp
  have hqcST := qcSourceTarget f hX hS E0 K0 eRing hqcRing
    ((hQCT S).2.2.2.1) ((hQCT X).2.2.2.1) hQpushE hQpullE hE0c_qc hK0c_qc
  have hU := hqcST.1
  have hV := hqcST.2
  refine ⟨hU, hV, ?_⟩
  haveI : IsIso (e.functor.map γloc) := Functor.map_isIso _ _
  haveI hι : IsIso ((ObjectProperty.ι qc).map
      (ObjectProperty.homMk (X := ⟨e.functor.obj _, hU⟩) (Y := ⟨e.functor.obj _, hV⟩)
        (e.functor.map γloc))) :=
    inferInstanceAs (IsIso (e.functor.map γloc))
  exact isIso_of_reflects_iso _ (ObjectProperty.ι qc)

/-- For a proper flat finitely presented morphism of quasi-compact quasi-separated schemes,
the canonical projection morphism is an isomorphism in the target's `D_qc` for a shifted
line bundle and a bounded-above complex with quasi-coherent cohomology.

The map is formed on the small étale sites. The localization comparison and the change of
scalars along the structure-sheaf isomorphism identify its target category with the ambient
derived category of `qcDerivedSubcategory`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula"]
theorem schemeLineProjectionFormula
    {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    let R := structureSheafCommRing (schemeStack S).toSchPseudofunctor
    let T := structureSheafCommRing (schemeStack X).toSchPseudofunctor
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let B := SheafOfModules.{u + 1} (ringCatSheaf R)
    let A := SheafOfModules.{u + 1} (ringCatSheaf T)
    let W := HomologicalComplex.quasiIso B (ComplexShape.up ℤ)
    let Q := @DerivedCategory.Q B _ _ (HasDerivedCategory.standard B)
    letI : LocallySmall.{u + 1} _ := derivedSheafLocallySmall (ringCatSheaf R)
    letI : LocallySmall.{u + 1} _ := derivedSheafLocallySmall (ringCatSheaf T)
    letI : HasDerivedCategory.{u + 1} B := W.hasLocalizationOfLocallySmall Q
    letI : HasDerivedCategory.{u + 1} A :=
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
    letI := Classical.choose (Sheaf.moduleDirectImageAdjunction R T φ)
    letI : (moduleDirectImage φ).Additive := _root_.Child1 φ
    let eSize := Localization.uniq (DerivedCategory.Q (C := B)) Q W
    let comparison := structureSheafDerivedModuleEquivalence (schemeStack S) hS
    let eRing := Classical.choose (Classical.choose_spec (Classical.choose_spec comparison))
    let e := eSize.trans eRing.symm
    let C := SheafOfModules.{u + 1} (structureSheaf (schemeStack S).toSchPseudofunctor)
    letI : HasDerivedCategory C := HasDerivedCategory.standard C
    let qc := qcDerivedSubcategory (schemeStack S).toSchPseudofunctor
    let isIsoInQc {U V : DerivedCategory B} (g : U ⟶ V) :=
      ∃ (hU : qc (e.functor.obj U)) (hV : qc (e.functor.obj V)),
        IsIso (ObjectProperty.homMk
          (X := ⟨e.functor.obj U, hU⟩) (Y := ⟨e.functor.obj V, hV⟩) (e.functor.map g))
    let HModules := SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)
    let toComm := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison (schemeStack X)).hom
    ∀ (H : HModules),
      TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} H →
      ∀ (m : ℤ) (K : qc.FullSubcategory), (∃ n : ℤ, K.obj.IsLE n) →
        isIsoInQc ((canonicalProjectionMorphism R T φ).val
          (((DerivedCategory.singleFunctor A 0).obj (toComm.obj H))⟦m⟧) (e.inverse.obj K.obj)) := by
  intro R T hX hS φ B A W Q eSize comparison eRing e C qc isIsoInQc HModules toComm H hHinv m K hbdd
  haveI : TauCeti.SheafOfModules.IsInvertible H := hHinv
  exact schemeLineProjectionFormula_of_isQuasicoherent f H inferInstance m K hbdd

end HodgeAtoms

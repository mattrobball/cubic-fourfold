module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_mate_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_adjunction_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_projection_morphism_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- Canonical change of topology identifies the scheme-derived monoidal adjunctions
and their projection morphisms on the unbounded quasi-coherent subcategories. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility"]
theorem schemeOperationsCompatibility {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let Z := fun T : Scheme.{u} => (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
    let E := fun T : Scheme.{u} => structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let QZ := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    let QE := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    letI : L(fZ).Braided := pullback_symmetric_monoidal _ _ fZ
    letI : L(fE).Braided := pullback_symmetric_monoidal _ _ fE
    letI : L(εX).Braided := pullback_symmetric_monoidal _ _ εX
    letI : L(εS).Braided := pullback_symmetric_monoidal _ _ εS
    let adjZ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
    let adjE := (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
    let θ := schemeEtaleZariskiDerivedPullbackComparison f
    let b := schemeEtaleZariskiDerivedDirectImageComparison f
    let γZ := (canonicalProjectionMorphism _ _ fZ).1
    let γE := (canonicalProjectionMorphism _ _ fE).1
    (∀ T : Scheme.{u},
      let Y := (schemeStack T).toSchPseudofunctor
      let hT : IsDeligneMumford (schemeStack T) :=
        algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
      let Z := (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
      let E := structureSheafCommRing Y
      let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u,u + 1} T)
      let ME := SheafOfModules.{u + 1} (structureSheaf Y)
      let NZ := SheafOfModules.{u + 1} (ringCatSheaf Z)
      let NE := SheafOfModules.{u + 1} (ringCatSheaf E)
      letI : HasDerivedCategory MZ := HasDerivedCategory.standard MZ
      letI : HasDerivedCategory ME := HasDerivedCategory.standard ME
      letI : HasDerivedCategory.{u + 1} NZ := inferInstance
      letI : HasDerivedCategory.{u + 1} NE := inferInstance
      let rZ := SheafOfModules.restrictScalars.{u + 1} (zariskiLiftedCommRingSheaf.{u,u + 1} T).2.hom
      let rE := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison (schemeStack T)).hom
      ∃ (eZ : DerivedCategory MZ ≌ DerivedCategory NZ)
        (eE : DerivedCategory ME ≌ DerivedCategory NE),
        Nonempty (DerivedCategory.Q ⋙ eZ.functor ≅
          rZ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ∧
        Nonempty (DerivedCategory.Q ⋙ eE.functor ≅
          rE.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ∧
        (∀ K : DerivedCategory MZ,
          (∀ i, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u,u + 1} T)
            ((DerivedCategory.homologyFunctor MZ i).obj K)) ↔
          (∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
            ((DerivedCategory.homologyFunctor NZ i).obj (eZ.functor.obj K)))) ∧
        (∀ K : DerivedCategory ME, qcDerivedSubcategory Y K ↔
          (∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf E)
            ((DerivedCategory.homologyFunctor NE i).obj (eE.functor.obj K)))) ∧
        Nonempty ((etaleZariskiDerivedAdjunction T).1 ⋙ eE.functor ≅
          eZ.functor ⋙ ringedToposTotalLeftPullback Z E (etaleZariskiRingedToposMorphism T))) ∧
    ((∀ T, QZ T (𝟙_ _) ∧ QE T (𝟙_ _) ∧
      (∀ A B, QZ T A → QZ T B → QZ T (A ⊗ B)) ∧
      (∀ A B, QE T A → QE T B → QE T (A ⊗ B)) ∧
      (∀ A, QZ T A → QE T ((L(etaleZariskiRingedToposMorphism T)).obj A))) ∧
    (∀ K, QZ S K → QZ X (L(fZ).obj K)) ∧
    (∀ K, QE S K → QE X (L(fE).obj K)) ∧
    (∀ A, QZ X A → QZ S ((unboundedTotalDirectImage fZ).obj A)) ∧
    (∀ A, QE X A → QE S ((unboundedTotalDirectImage fE).obj A))) ∧
    (∀ A, QZ X A → IsIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app A)) ∧
    (NatTrans.IsMonoidal (schemeEtaleZariskiDerivedPullbackComparison f).hom) ∧
    ((∀ K, L(εS).map (adjZ.unit.app K) ≫ b.app (L(fZ).obj K) =
      adjE.unit.app (L(εS).obj K) ≫ (unboundedTotalDirectImage fE).map (θ.inv.app K)) ∧
    (∀ A, L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A) =
      θ.inv.app ((unboundedTotalDirectImage fZ).obj A) ≫ L(εX).map (adjZ.counit.app A))) ∧
    (∀ A K, L(εS).map (γZ A K) ≫ b.app (A ⊗ L(fZ).obj K) ≫
        (unboundedTotalDirectImage fE).map ((Functor.Monoidal.μIso L(εX) A (L(fZ).obj K)).inv ≫
          tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K)) =
      (Functor.Monoidal.μIso L(εS) ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
        tensorHom (b.app A) (𝟙 (L(εS).obj K)) ≫ γE (L(εX).obj A) (L(εS).obj K)) := by
  dsimp only
  exact ⟨schemeEtaleZariskiDerivedCoefficientTransport, schemeEtaleZariskiQcOperations f,
    schemeEtaleZariskiDerivedMate_isIso f, schemeEtaleZariskiDerivedPullback_monoidal f,
    schemeEtaleZariskiDerivedAdjunctionCompatibility f,
    schemeEtaleZariskiProjectionMorphismCompatibility f⟩

end HodgeAtoms.SchemeEtaleZariski

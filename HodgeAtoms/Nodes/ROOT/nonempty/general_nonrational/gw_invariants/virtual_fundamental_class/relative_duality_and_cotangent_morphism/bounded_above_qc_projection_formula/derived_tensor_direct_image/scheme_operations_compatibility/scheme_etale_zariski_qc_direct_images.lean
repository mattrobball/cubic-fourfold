module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_change_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_universe_bridge

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- For a proper flat finitely presented morphism between quasi-compact quasi-separated
schemes, unbounded derived direct image along either its universe-lifted Zariski morphism or
its induced étale morphism preserves quasi-coherent cohomology. -/
@[blueprint "scheme_etale_zariski_qc_direct_images"]
theorem schemeEtaleZariskiQcDirectImages {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let Z := fun T : Scheme.{u} => (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
    let E := fun T : Scheme.{u} => structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let QZ := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T)))) =>
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))) K
    let QE := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E T)))) =>
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (E T))) K
    (∀ A, QZ X A → QZ S ((unboundedTotalDirectImage fZ).obj A)) ∧
      (∀ A, QE X A → QE S ((unboundedTotalDirectImage fE).obj A)) := by
  intro hX hS fZ fE Z E QZ QE
  have unboundedTotalDirectImageHomologyInSmallOfStandard
      {C D : Type (u + 1)} [SmallCategory.{u + 1} C] [SmallCategory.{u + 1} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
      (φ : Sheaf.RingedToposMorphism R S)
      [hAdd : (Sheaf.moduleDirectImage φ).Additive]
      (iS : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S)))
      (iR : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R)))
      (jS : HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} (ringCatSheaf S)))
      (jR : HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} (ringCatSheaf R)))
      (hpres : ∀ M : @DerivedCategory _ _ _ jS,
        @DerivedCategory.homologyIn _ _ _ jS
            (SheafOfModules.isQuasicoherent (ringCatSheaf S)) M →
          @DerivedCategory.homologyIn _ _ _ jR
            (SheafOfModules.isQuasicoherent (ringCatSheaf R))
            ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jS jR hAdd).obj M)) :
      ∀ M : @DerivedCategory _ _ _ iS,
        @DerivedCategory.homologyIn _ _ _ iS
            (SheafOfModules.isQuasicoherent (ringCatSheaf S)) M →
          @DerivedCategory.homologyIn _ _ _ iR
            (SheafOfModules.isQuasicoherent (ringCatSheaf R))
            ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd).obj M) := by
    intro M hM
    have hess : (@DerivedCategory.Q _ _ _ iS).EssSurj :=
      Localization.essSurj _ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    obtain ⟨X, ⟨e⟩⟩ := hess.mem_essImage M
    have hQM : @DerivedCategory.homologyIn _ _ _ iS
        (SheafOfModules.isQuasicoherent (ringCatSheaf S))
        ((@DerivedCategory.Q _ _ _ iS).obj X) :=
      (@DerivedCategory.homologyIn _ _ _ iS
        (SheafOfModules.isQuasicoherent (ringCatSheaf S))).prop_of_iso e.symm hM
    have hX : ∀ n : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf S)
          ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).obj X) :=
      (HodgeAtoms.Stack.homologyIn_Q_iff_complexHomology iS
        (SheafOfModules.isQuasicoherent (ringCatSheaf S)) X).mp hQM
    have hQX : @DerivedCategory.homologyIn _ _ _ jS
        (SheafOfModules.isQuasicoherent (ringCatSheaf S))
        ((@DerivedCategory.Q _ _ _ jS).obj X) :=
      (HodgeAtoms.Stack.homologyIn_Q_iff_complexHomology jS
        (SheafOfModules.isQuasicoherent (ringCatSheaf S)) X).mpr hX
    have hOut := hpres _ hQX
    apply (@DerivedCategory.homologyIn_iff _ _ _ iR
      (SheafOfModules.isQuasicoherent (ringCatSheaf R)) _).mpr
    intro n
    have hOutN := (@DerivedCategory.homologyIn_iff _ _ _ jR
      (SheafOfModules.isQuasicoherent (ringCatSheaf R)) _).mp hOut n
    obtain ⟨eIso⟩ := HodgeAtoms.Stack.unboundedTotalDirectImage_homology_Q_obj_iso
      φ iS iR jS jR X n
    have hSmallQ : SheafOfModules.isQuasicoherent (ringCatSheaf R)
        ((@DerivedCategory.homologyFunctor _ _ _ iR n).obj
          ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd).obj
            ((@DerivedCategory.Q _ _ _ iS).obj X))) :=
      (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso eIso hOutN
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
      ((@DerivedCategory.homologyFunctor _ _ _ iR n).mapIso
        ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd).mapIso e)) hSmallQ
  have schemeEtaleDirectImagePreservesQcSmall
      {Y T : Scheme.{u}} (g : Y ⟶ T) [QuasiCompact g] [QuasiSeparated g]
      (hT : IsDeligneMumford (schemeStack T)) (hY : IsDeligneMumford (schemeStack Y)) :
      letI : HasDerivedCategory.{u + 1}
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) :=
        etaleHasDerivedCategory Y
      letI : HasDerivedCategory.{u + 1}
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) :=
        etaleHasDerivedCategory T
      ∀ M : DerivedCategory
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
        DerivedCategory.homologyIn
            (SheafOfModules.isQuasicoherent
              (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
          DerivedCategory.homologyIn
            (SheafOfModules.isQuasicoherent
              (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
            ((unboundedTotalDirectImage
              (inducedEtaleRingedToposMorphism (schemeStackMap g) hT hY)).obj M) := by
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap g) hT hY
    let iS := etaleHasDerivedCategory Y
    let iR := etaleHasDerivedCategory T
    let jS : HasDerivedCategory.{u + 2}
        (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    let jR : HasDerivedCategory.{u + 2}
        (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI hAdd : (Sheaf.moduleDirectImage φ).Additive := _root_.Child1 _
    have hpres : ∀ M : @DerivedCategory _ _ _ jS,
        @DerivedCategory.homologyIn _ _ _ jS
            (SheafOfModules.isQuasicoherent
              (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
          @DerivedCategory.homologyIn _ _ _ jR
            (SheafOfModules.isQuasicoherent
              (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
            ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jS jR hAdd).obj M) := by
      letI : HasDerivedCategory.{u + 2}
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := jS
      letI : HasDerivedCategory.{u + 2}
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := jR
      letI : (Sheaf.moduleDirectImage φ).Additive := hAdd
      exact HodgeAtoms.Stack.schemeEtaleDirectImagePreservesQc g
    exact unboundedTotalDirectImageHomologyInSmallOfStandard φ iS iR jS jR hpres
  have topologyUnitIsIso
      (T : Scheme.{u})
      (A : DerivedCategory
        (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)))
      (hA : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
          ((DerivedCategory.homologyFunctor _ i).obj A)) :
      IsIso ((derivedPullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T)).derivedAdj.unit.app A) := by
    let oldZ := zariskiLiftedStructureSheaf.{u, u + 1} T
    let oldE := structureSheaf (schemeStack T).toSchPseudofunctor
    let newZ := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let newE := structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let MZ := SheafOfModules.{u + 1} oldZ
    let ME := SheafOfModules.{u + 1} oldE
    let NZ := SheafOfModules.{u + 1} (ringCatSheaf newZ)
    let NE := SheafOfModules.{u + 1} (ringCatSheaf newE)
    letI : HasDerivedCategory MZ := HasDerivedCategory.standard MZ
    letI : HasDerivedCategory ME := HasDerivedCategory.standard ME
    letI : HasDerivedCategory.{u + 1} NZ := inferInstance
    letI : HasDerivedCategory.{u + 1} NE := inferInstance
    rcases schemeEtaleZariskiDerivedCoefficientTransport T with
      ⟨eZ, eE, _, _, hQZ, hQE, ⟨hComp⟩⟩
    let oldAdj := etaleZariskiDerivedAdjunction T
    let newAdj :=
      (derivedPullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T)).derivedAdj
    let adjOldComp := oldAdj.2.2.comp eE.toAdjunction
    let adjNewComp := eZ.toAdjunction.comp newAdj
    let A₀ := eZ.inverse.obj A
    have hA₀new : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
          ((DerivedCategory.homologyFunctor _ i).obj (eZ.functor.obj A₀)) := by
      intro i
      exact (SheafOfModules.isQuasicoherent
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)).prop_of_iso
        ((DerivedCategory.homologyFunctor _ i).mapIso (eZ.counitIso.app A)).symm (hA i)
    have hA₀ : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} T)
          ((DerivedCategory.homologyFunctor _ i).obj A₀) :=
      (hQZ A₀).mpr hA₀new
    have hUnitOld := etaleZariskiDerivedUnit T A₀ hA₀
    let mate := conjugateIsoEquiv adjNewComp adjOldComp hComp
    have hUnitSquare : adjNewComp.unit.app A₀ ≫ mate.hom.app _ =
        adjOldComp.unit.app A₀ ≫ (eE.inverse ⋙ oldAdj.2.1).map (hComp.hom.app A₀) := by
      simpa [mate] using
        (CategoryTheory.unit_conjugateEquiv adjNewComp adjOldComp hComp.hom A₀)
    letI : IsIso (oldAdj.2.2.unit.app A₀) := hUnitOld.2
    letI : IsIso (eE.toAdjunction.unit.app (oldAdj.1.obj A₀)) := inferInstance
    have hOldCompUnit : IsIso (adjOldComp.unit.app A₀) := by
      rw [CategoryTheory.Adjunction.comp_unit_app]
      infer_instance
    have hCompositeUnit : IsIso (adjNewComp.unit.app A₀ ≫ mate.hom.app _) := by
      rw [hUnitSquare]
      infer_instance
    have hNewCompUnit : IsIso (adjNewComp.unit.app A₀) :=
      (CategoryTheory.isIso_comp_right_iff _ _).mp hCompositeUnit
    have hMappedUnit : IsIso (eZ.inverse.map (newAdj.unit.app (eZ.functor.obj A₀))) := by
      have hCompUnit := CategoryTheory.Adjunction.comp_unit_app eZ.toAdjunction newAdj A₀
      rw [hCompUnit] at hNewCompUnit
      exact (CategoryTheory.isIso_comp_left_iff _ _).mp hNewCompUnit
    haveI : eZ.symm.functor.FullyFaithful := eZ.symm.fullyFaithfulFunctor
    letI : IsIso (eZ.symm.functor.map (newAdj.unit.app (eZ.functor.obj A₀))) := by
      simpa using hMappedUnit
    have hUnitAtLift : IsIso (newAdj.unit.app (eZ.functor.obj A₀)) :=
      eZ.symm.fullyFaithfulFunctor.isIso_of_isIso_map _
    letI : IsIso (newAdj.unit.app (eZ.functor.obj A₀)) := hUnitAtLift
    have hUnitNaturality :
        eZ.counitIso.hom.app A ≫ newAdj.unit.app A =
          newAdj.unit.app (eZ.functor.obj (eZ.inverse.obj A)) ≫
            ((ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)) ⋙
              unboundedTotalDirectImage (etaleZariskiRingedToposMorphism T)).map
              (eZ.counitIso.hom.app A) := by
      simpa only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map,
        CategoryTheory.Functor.comp_obj] using
        (newAdj.unit.naturality (eZ.counitIso.hom.app A))
    have hUnitComposite : IsIso (eZ.counitIso.hom.app A ≫ newAdj.unit.app A) := by
      rw [hUnitNaturality]
      infer_instance
    exact (CategoryTheory.isIso_comp_left_iff _ _).mp hUnitComposite
  have topologyRightPreservesQc
      (T : Scheme.{u})
      (B : DerivedCategory
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))))
      (hB : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
          ((DerivedCategory.homologyFunctor _ i).obj B)) :
      ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
          ((DerivedCategory.homologyFunctor _ i).obj
            ((unboundedTotalDirectImage (etaleZariskiRingedToposMorphism T)).obj B)) := by
    let oldZ := zariskiLiftedStructureSheaf.{u, u + 1} T
    let oldE := structureSheaf (schemeStack T).toSchPseudofunctor
    let newZ := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let newE := structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let MZ := SheafOfModules.{u + 1} oldZ
    let ME := SheafOfModules.{u + 1} oldE
    let NZ := SheafOfModules.{u + 1} (ringCatSheaf newZ)
    let NE := SheafOfModules.{u + 1} (ringCatSheaf newE)
    letI : HasDerivedCategory MZ := HasDerivedCategory.standard MZ
    letI : HasDerivedCategory ME := HasDerivedCategory.standard ME
    letI : HasDerivedCategory.{u + 1} NZ := inferInstance
    letI : HasDerivedCategory.{u + 1} NE := inferInstance
    rcases schemeEtaleZariskiDerivedCoefficientTransport T with
      ⟨eZ, eE, _, _, hQZ, hQE, ⟨hComp⟩⟩
    let oldAdj := etaleZariskiDerivedAdjunction T
    let newAdj :=
      (derivedPullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T)).derivedAdj
    let adjOldComp := oldAdj.2.2.comp eE.toAdjunction
    let adjNewComp := eZ.toAdjunction.comp newAdj
    let B₀ := eE.inverse.obj B
    have hB₀new : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
          ((DerivedCategory.homologyFunctor _ i).obj (eE.functor.obj B₀)) := by
      intro i
      exact (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).prop_of_iso
        ((DerivedCategory.homologyFunctor _ i).mapIso (eE.counitIso.app B).symm) (hB i)
    have hB₀ : qcDerivedSubcategory (schemeStack T).toSchPseudofunctor B₀ :=
      (hQE B₀).mpr hB₀new
    have hOldImage := etaleZariskiDerivedCounit T B₀ hB₀
    let mate := conjugateIsoEquiv adjNewComp adjOldComp hComp
    have hNewImage : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent
          (zariskiLiftedStructureSheaf.{u, u + 1} T)
          ((DerivedCategory.homologyFunctor _ i).obj
            (eZ.inverse.obj ((unboundedTotalDirectImage (etaleZariskiRingedToposMorphism T)).obj B))) := by
      intro i
      exact (SheafOfModules.isQuasicoherent
        (zariskiLiftedStructureSheaf.{u, u + 1} T)).prop_of_iso
        ((DerivedCategory.homologyFunctor _ i).mapIso (mate.app B).symm) (hOldImage.1 i)
    have hNewImageTransported : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
          ((DerivedCategory.homologyFunctor _ i).obj
            (eZ.functor.obj (eZ.inverse.obj
              ((unboundedTotalDirectImage (etaleZariskiRingedToposMorphism T)).obj B)))) :=
      (hQZ (eZ.inverse.obj ((unboundedTotalDirectImage (etaleZariskiRingedToposMorphism T)).obj B))).mp hNewImage
    intro i
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso
        (eZ.counitIso.app ((unboundedTotalDirectImage (etaleZariskiRingedToposMorphism T)).obj B)))
      (hNewImageTransported i)
  letI : QuasiCompact f := (AlgebraicGeometry.quasiCompact_iff_compactSpace f).2 inferInstance
  letI : QuasiSeparated f := (AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace f).2 inferInstance
  constructor
  · intro A hA
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (E X))) :=
      etaleHasDerivedCategory X
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (E S))) :=
      etaleHasDerivedCategory S
    let adjFZ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
    let adjFE := (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
    let adjεX := (derivedPullbackDirectImageAdjunction _ _ εX).derivedAdj
    let adjεS := (derivedPullbackDirectImageAdjunction _ _ εS).derivedAdj
    have hUnitX : IsIso (adjεX.unit.app A) :=
      topologyUnitIsIso X A ((DerivedCategory.homologyIn_iff A).mp hA)
    let K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E X))) :=
      (ringedToposTotalLeftPullback _ _ εX).obj A
    have hKall : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf (E X))
          ((DerivedCategory.homologyFunctor _ i).obj K) :=
      schemeEtaleZariskiQcChangeTopology X A ((DerivedCategory.homologyIn_iff A).mp hA)
    have hK : DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) K :=
      (DerivedCategory.homologyIn_iff K).mpr hKall
    have hEtale₀ := schemeEtaleDirectImagePreservesQcSmall f
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X) K hK
    have hEtale : QE S ((unboundedTotalDirectImage fE).obj K) := by
      exact hEtale₀
    have hEtaleAll : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf (E S))
          ((DerivedCategory.homologyFunctor _ i).obj ((unboundedTotalDirectImage fE).obj K)) :=
      (DerivedCategory.homologyIn_iff _).mp hEtale
    have hRhsAll := topologyRightPreservesQc S ((unboundedTotalDirectImage fE).obj K) hEtaleAll
    let directImageIso := conjugateIsoEquiv (adjFZ.comp adjεX) (adjεS.comp adjFE)
      (schemeEtaleZariskiDerivedPullbackComparison f).symm
    have hLhsCompositeAll : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))
          ((@DerivedCategory.homologyFunctor _ _ _ (zariskiHasDerivedCategory S) i).obj
            ((unboundedTotalDirectImage fZ).obj ((unboundedTotalDirectImage εX).obj K))) := by
      intro i
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))).prop_of_iso
        ((@DerivedCategory.homologyFunctor _ _ _ (zariskiHasDerivedCategory S) i).mapIso
          (directImageIso.app K).symm) (hRhsAll i)
    have hLhs : QZ S ((unboundedTotalDirectImage fZ).obj ((unboundedTotalDirectImage εX).obj K)) :=
      (@DerivedCategory.homologyIn_iff _ _ _ (zariskiHasDerivedCategory S)
        (SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))) _).mpr hLhsCompositeAll
    have hLhsAll := (@DerivedCategory.homologyIn_iff _ _ _ (zariskiHasDerivedCategory S)
      (SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))) _).mp hLhs
    have hFinalAll : ∀ i : ℤ,
        SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))
          ((@DerivedCategory.homologyFunctor _ _ _ (zariskiHasDerivedCategory S) i).obj
            ((unboundedTotalDirectImage fZ).obj A)) := by
      intro i
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))).prop_of_iso
        ((@DerivedCategory.homologyFunctor _ _ _ (zariskiHasDerivedCategory S) i).mapIso
          ((unboundedTotalDirectImage fZ).mapIso (asIso (adjεX.unit.app A))).symm)
        (hLhsAll i)
    exact (@DerivedCategory.homologyIn_iff _ _ _ (zariskiHasDerivedCategory S)
      (SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))) _).mpr hFinalAll
  · intro A hA
    exact schemeEtaleDirectImagePreservesQcSmall f
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X) A hA

end HodgeAtoms.SchemeEtaleZariski

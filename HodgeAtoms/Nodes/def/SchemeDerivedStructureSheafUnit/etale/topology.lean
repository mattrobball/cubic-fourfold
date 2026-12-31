module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.etale.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_universe_bridge

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1

set_option quotPrecheck false in
local notation "Et[" T "]" => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- For every scheme, the unit of the derived change of topology from the Zariski to the étale site
is invertible at a complex with quasi-coherent cohomology. -/
theorem isIso_changeTopology_unit_app_of_isQuasicoherent (T : Scheme.{u})
    (A : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)))
    (hA : ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
        ((DerivedCategory.homologyFunctor _ i).obj A)) :
    IsIso ((derivedPullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism T)).derivedAdj.unit.app A) := by
  let : HasDerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} T)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory
      (SheafOfModules.{u + 1} (structureSheaf (schemeStack T).toSchPseudofunctor)) :=
    HasDerivedCategory.standard _
  obtain ⟨eZ, eE, _, _, hQZ, _, ⟨hComp⟩⟩ := schemeEtaleZariskiDerivedCoefficientTransport T
  refine isIso_unit_app_of_equivalences (etaleZariskiDerivedAdjunction T).2.2 _ eZ eE hComp A ?_
  refine (etaleZariskiDerivedUnit T (eZ.inverse.obj A) ((hQZ _).mpr fun i => ?_)).2
  exact (SheafOfModules.isQuasicoherent
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)).prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso (eZ.counitIso.app A)).symm (hA i)

/-- For every scheme, the counit of the derived change of topology from the Zariski to the étale
site is invertible at a complex with quasi-coherent cohomology. -/
theorem isIso_changeTopology_counit_app_of_isQuasicoherent (T : Scheme.{u})
    (B : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Et[T])))
    (hB : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Et[T])
      ((DerivedCategory.homologyFunctor _ i).obj B)) :
    IsIso ((derivedPullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism T)).derivedAdj.counit.app B) := by
  let : HasDerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} T)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory
      (SheafOfModules.{u + 1} (structureSheaf (schemeStack T).toSchPseudofunctor)) :=
    HasDerivedCategory.standard _
  obtain ⟨eZ, eE, _, _, _, hQE, ⟨hComp⟩⟩ := schemeEtaleZariskiDerivedCoefficientTransport T
  refine isIso_counit_app_of_equivalences (etaleZariskiDerivedAdjunction T).2.2 _ eZ eE hComp B ?_
  refine (etaleZariskiDerivedCounit T (eE.inverse.obj B) ((hQE _).mpr fun i => ?_)).2
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf Et[T])).prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso (eE.counitIso.app B)).symm (hB i)

/-- The étale derived direct image along a quasi-compact quasi-separated morphism of schemes
preserves quasi-coherent cohomology, for derived categories in the universe of the sites. -/
theorem etaleDirectImage_homology_isQuasicoherent {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g]
    (hT : IsDeligneMumford (schemeStack T)) (hY : IsDeligneMumford (schemeStack Y))
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Et[Y])))
    (hK : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Et[Y])
      ((DerivedCategory.homologyFunctor _ i).obj K)) (i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf Et[T])
      ((DerivedCategory.homologyFunctor _ i).obj
        ((unboundedTotalDirectImage
          (inducedEtaleRingedToposMorphism (schemeStackMap g) hT hY)).obj K)) := by
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap g) hT hY
  let iY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Et[Y])) :=
    etaleHasDerivedCategory Y
  let iT : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Et[T])) :=
    etaleHasDerivedCategory T
  have hess : (@DerivedCategory.Q _ _ _ iY).EssSurj :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  obtain ⟨X, ⟨e⟩⟩ := hess.mem_essImage K
  have hX : ∀ n : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Et[Y])
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).obj X) :=
    (homologyIn_Q_iff_complexHomology iY _ X).mp
      ((DerivedCategory.homologyIn _).prop_of_iso e.symm
        ((@DerivedCategory.homologyIn_iff _ _ _ iY _ _).mpr hK))
  obtain ⟨eIso⟩ := unboundedTotalDirectImage_homology_Q_obj_iso φ iY iT
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) X i
  refine (SheafOfModules.isQuasicoherent (ringCatSheaf Et[T])).prop_of_iso
    (eIso ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso
      ((unboundedTotalDirectImage φ).mapIso e)) ?_
  exact (@DerivedCategory.homologyIn_iff _ _ _ (HasDerivedCategory.standard _) _ _).mp
    (schemeEtaleDirectImagePreservesQc g _
      ((homologyIn_Q_iff_complexHomology (HasDerivedCategory.standard _) _ X).mpr hX)) i

end HodgeAtoms.SchemeEtaleZariski

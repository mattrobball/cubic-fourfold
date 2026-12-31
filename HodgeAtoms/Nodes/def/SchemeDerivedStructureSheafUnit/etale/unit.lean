module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit.api
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedStructureSheafUnit_apply
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.etale.comparison
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.etale.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison.structure_sheaf_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_adjunction_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nativeEtalePullbackComparisonIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.native_zariski_derived_pushforward_comparison_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Zar[" T "]" => (zariskiLiftedCommRingSheaf.{0, 1} T).1

/-- A quasi-coherent module on the lifted Zariski site of a scheme, placed in degree zero, has
quasi-coherent cohomology. -/
theorem homology_single_isQuasicoherent (T : Scheme.{0})
    (M : SheafOfModules.{1} (ringCatSheaf Zar[T]))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf Zar[T]) M) (i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf Zar[T])
      ((DerivedCategory.homologyFunctor _ i).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  by_cases hi : i = 0
  · subst hi
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf Zar[T])).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · exact Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
      (Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj M hi)

/-- The Zariski lift of the structure sheaf of a scheme, in degree zero, has quasi-coherent
cohomology. -/
theorem liftedStructureSheaf_homology_isQuasicoherent (T : Scheme.{0}) (i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf Zar[T])
      ((DerivedCategory.homologyFunctor _ i).obj
        ((nativeZariskiDerivedLift T).obj (Scheme.Modules.derivedStructureSheaf T))) := by
  have hExact := nativeZariskiModuleLift_exact T
  let := hExact.1
  let := hExact.2.1
  let := hExact.2.2
  have hM : SheafOfModules.isQuasicoherent (ringCatSheaf Zar[T])
      ((nativeZariskiModuleLift T).obj (SheafOfModules.unit T.ringCatSheaf)) :=
    nativeZariskiModuleLift_isQuasicoherent _ (Scheme.Modules.isFiniteLocallyFree T).prop_unit
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf Zar[T])).prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso
      (((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor 0).app
        (SheafOfModules.unit T.ringCatSheaf))).symm
    (homology_single_isQuasicoherent _ _ hM i)

/-- If the derived structure-sheaf unit of a morphism of schemes is an isomorphism, then so is the
unit of the derived adjunction on the lifted Zariski sites at the lifted structure sheaf. -/
theorem isIso_lifted_unit_of_derivedStructureSheafUnit {X Y : Scheme.{0}} (f : X ⟶ Y)
    (h : IsIso (Scheme.Modules.derivedStructureSheafUnit f)) :
    IsIso ((derivedPullbackDirectImageAdjunction _ _
      (zariskiLiftedRingedToposMorphism.{0, 1} f)).derivedAdj.unit.app
        ((nativeZariskiDerivedLift Y).obj (Scheme.Modules.derivedStructureSheaf Y))) := by
  let adj := (derivedPullbackDirectImageAdjunction _ _
    (zariskiLiftedRingedToposMorphism.{0, 1} f)).derivedAdj
  let O := Scheme.Modules.derivedStructureSheaf Y
  have hu : IsIso ((Scheme.Modules.derivedAdjunction f).unit.app O) := by
    rw [Scheme.Modules.derivedStructureSheafUnit_apply] at h
    exact IsIso.of_isIso_comp_right _ ((Stacks.Duality.derivedPushforward f).map
      (Scheme.Modules.derivedPullbackStructureSheafIso f).hom)
  have hp : IsIso ((nativeZariskiDerivedPullbackComparison f).app O) :=
    nativeZariskiDerivedPullbackComparison_single_isIso_of_flat f
      (SheafOfModules.unit Y.ringCatSheaf) (Scheme.Modules.isFiniteLocallyFree Y).prop_unit 0
  have hc : IsIso ((nativeZariskiDerivedPushforwardComparison f).app _) :=
    (NatTrans.isIso_app_iff_of_iso (nativeZariskiDerivedPushforwardComparison f)
      (Scheme.Modules.derivedPullbackStructureSheafIso f)).mpr
      (nativeZariskiDerivedPushforwardComparison_isIso_single f
        (SheafOfModules.unit X.ringCatSheaf))
  have hform := nativeZariskiDerivedPullbackComparison_app f O
  rw [← Category.assoc, ← Functor.map_comp] at hform
  exact isIso_unit_app_of_eq adj _ _ hform hp inferInstance

/-- Let `f` be a quasi-compact quasi-separated morphism of schemes. If the unit from the structure
sheaf of the target to the derived direct image of the structure sheaf of the source is an
isomorphism on the Zariski sites, then it is an isomorphism on the small étale sites. -/
theorem isIso_derivedStructureSheafPushforwardUnit_schemeStackMap {X Y : Scheme.{0}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (hX : IsDeligneMumford (schemeStack X)) (hY : IsDeligneMumford (schemeStack Y))
    (h : IsIso (Scheme.Modules.derivedStructureSheafUnit f)) :
    IsIso (derivedStructureSheafPushforwardUnit (schemeStackMap f) hX hY).2 := by
  refine isIso_derivedStructureSheafPushforwardUnit_of_unit _ hX hY ?_
  let K := (nativeZariskiDerivedLift Y).obj (Scheme.Modules.derivedStructureSheaf Y)
  have hZ := isIso_lifted_unit_of_derivedStructureSheafUnit f h
  have hb := isIso_derivedDirectImageComparison_app_of_isQuasicoherent f _
    ((schemeEtaleZariskiQcPullbacks f).1 K (liftedStructureSheaf_homology_isQuasicoherent Y))
  have hsq := (schemeEtaleZariskiDerivedAdjunctionCompatibility f).1 K
  have hE : IsIso ((derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap f) hY hX)).derivedAdj.unit.app
        ((ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism Y)).obj K)) := by
    refine isIso_left_of_comp_eq hsq.symm ?_ inferInstance
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) hb
  have := nativeEtaleStructureSheaf_isIso Y
  exact (NatTrans.isIso_app_iff_of_iso _ (asIso (nativeEtaleStructureSheaf Y))).mp hE

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_projection_morphism_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.stable_map_universal_square_extra_monotone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineTraceAtlasDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_quasicompact_quasiseparated_smooth_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_base_change_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_qcoh_tensor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Sheaf (canonicalProjectionMorphism ringedToposTotalLeftPullback)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option synthInstance.maxSize 512

/-- Quasi-coherence of all homology sheaves of a derived object on a
Deligne--Mumford stack, through the inverse etale derived-module equivalence,
is membership in the quasi-coherent derived subcategory. -/
theorem etaleQcDerivedSubcategory_iff (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X)
    (E : DerivedCategory.{1} (DifferentialStackModules X)) :
    qcDerivedSubcategory X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence X hX).inverse.obj E) ↔
    ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj E).IsQuasicoherent := by
  let Rr := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{1} (ringCatSheaf Rr)
  let hsmall : HasDerivedCategory.{1} A :=
    smallSheafModuleDerivedCategory_dm_derived_base_change_comparison (ringCatSheaf Rr)
  let e := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (structureSheafDerivedModuleEquivalence X hX)))
  have hinv : (etaleDerivedModuleEquivalence X hX).inverse =
      (Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor ⋙ e.inverse :=
    etaleDerivedModuleEquivalence_inverse X hX
  obtain ⟨-, hiff⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (structureSheafDerivedModuleEquivalence X hX)))
  haveI : (@DerivedCategory.Q A _ _ hsmall).EssSurj :=
    CategoryTheory.Localization.essSurj _
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  let K0 := (@DerivedCategory.Q A _ _ hsmall).objPreimage E
  have hK0 : (@DerivedCategory.Q A _ _ hsmall).obj K0 ≅ E :=
    (@DerivedCategory.Q A _ _ hsmall).objObjPreimageIso _
  have isoChain : ∀ i : ℤ,
      ((@DerivedCategory.homologyFunctor A _ _ hsmall i).obj E) ≅
        ((@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).obj
          ((Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
            (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
            (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor.obj E)) :=
    fun i =>
      (((@DerivedCategory.homologyFunctor A _ _ hsmall i).mapIso hK0.symm).trans
        ((@DerivedCategory.homologyFunctorFactors A _ _ hsmall i).app K0)).trans
        (((@DerivedCategory.homologyFunctorFactors A _ _
          (HasDerivedCategory.standard A) i).symm.app K0).trans
          (((@DerivedCategory.homologyFunctor A _ _
            (HasDerivedCategory.standard A) i).mapIso
            ((CategoryTheory.Localization.compUniqFunctor _ _ _).app K0).symm).trans
            ((@DerivedCategory.homologyFunctor A _ _
              (HasDerivedCategory.standard A) i).mapIso
              ((Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
                (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
                (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor.mapIso
                hK0))))
  constructor
  · intro hqc i
    rw [hinv, Functor.comp_obj] at hqc
    have h1 := (hiff _).mp hqc i
    have h2 : SheafOfModules.isQuasicoherent (ringCatSheaf Rr)
        ((@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).obj
          ((Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
            (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
            (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor.obj E)) :=
      (SheafOfModules.isQuasicoherent (ringCatSheaf Rr)).prop_of_iso
        ((@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).mapIso
          (e.counitIso.app _)) h1
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf Rr)).prop_of_iso
      (isoChain i).symm h2
  · intro hE
    rw [hinv, Functor.comp_obj]
    refine (hiff _).mpr (fun i => ?_)
    refine (SheafOfModules.isQuasicoherent (ringCatSheaf Rr)).prop_of_iso
      (((@DerivedCategory.homologyFunctor A _ _
        (HasDerivedCategory.standard A) i).mapIso (e.counitIso.app _)).symm) ?_
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf Rr)).prop_of_iso
      (isoChain i) (hE i)
end HodgeAtoms.Stack

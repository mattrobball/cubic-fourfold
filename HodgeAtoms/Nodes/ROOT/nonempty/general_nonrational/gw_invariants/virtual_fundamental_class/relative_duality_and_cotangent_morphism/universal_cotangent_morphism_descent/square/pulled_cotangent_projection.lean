module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.cotangent_etale_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_projection_formula_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.qc_iff

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The nodal projection formula applies to the derived pullback of a
relative cotangent object along any morphism of Deligne–Mumford stacks. -/
theorem nodalPulledCotangentProjectionIso {V T B : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom V T)
    (hV : IsDeligneMumford V) (hT : IsDeligneMumford T)
    (hrep : IsRepresentableWith (fun _ _ _ => True) π)
    (hc : HodgeAtoms.hasAffineNodalSchemeCharts π)
    (N : DifferentialStackModules V)
    [TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing V.toSchPseudofunctor)) N]
    {M : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M) (hM : IsDeligneMumford M)
    {p : StackInGroupoids.Hom M B} (hB : IsAlgebraicStack B)
    (P : RelativeDmCotangentPresentation p) :
    IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing T.toSchPseudofunctor)
      (structureSheafCommRing V.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hT hV)).1
      ((DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj N)
      ((dmStackDerivedPullback g hM hT).obj (P.cotangentObject hM hB))) := by
  refine nodalProjectionFormulaIso π hV hT hrep hc N _ ⟨0, ?_⟩ ?_
  · rw [dmStackDerivedPullback_eq]
    exact (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
      _ _ (inducedEtaleRingedToposMorphism g hM hT)).2.1 0
        (P.cotangentObject hM hB) (relativeDmCotangent_isLE P hM hB)
  · rw [dmStackDerivedPullback_eq]
    exact stacksTag08F4DerivedPullbackQcoh g hM hT (P.cotangentObject hM hB)
      ((etaleQcDerivedSubcategory_iff M hM _).mp
        (relativeDmCotangentEtaleDerivedQcoherent P hM hB))

end HodgeAtoms.Stack

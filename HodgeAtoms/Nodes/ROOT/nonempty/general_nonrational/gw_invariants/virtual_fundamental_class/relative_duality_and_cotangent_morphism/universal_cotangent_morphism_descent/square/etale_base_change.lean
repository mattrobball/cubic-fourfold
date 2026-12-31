module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_mate_via_apex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

/-- Étale base change along a scheme chart holds at any specified
Cartesian apex for a representable morphism of Deligne–Mumford stacks. -/
theorem nodalCartesianDerivedComparison_isIso_of_etale
    {U M V : StackInGroupoids.{0}} {S : Scheme.{0}}
    {π : StackInGroupoids.Hom U M} {g : StackInGroupoids.Hom (schemeStack S) M}
    {k : StackInGroupoids.Hom V U} {q : StackInGroupoids.Hom V (schemeStack S)}
    (sq : TwoCartesianSquareAt π g k q)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hV : IsDeligneMumford V) (hS : IsDeligneMumford (schemeStack S))
    (hπ : IsRepresentableWith (fun _ _ _ => True) π)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (A : DerivedCategory.{1} (DifferentialStackModules U)) :
    IsIso (nodalCartesianDerivedComparison sq hU hM hV hS A) := by
  have hP := dmStackFibreProduct_isDeligneMumford π g hU hM hS
  obtain ⟨e, ep, eq, he⟩ := nodalCartesianMate_viaApex sq hU hM hV hS hP
  rw [he A, etaleDerivedBaseChangeViaApex_eq]
  dsimp only
  rw [etaleBaseChangeMateAt_eq, etaleApexPullbackComparisonAt_eq]
  refine IsIso.comp_isIso' (IsIso.comp_isIso'
    (dmEtaleBaseChange π g hU hM hS hP hπ hg A) ?_) ?_
  · rw [etaleApexPushforwardComparison_eq, NatTrans.comp_app]
    refine IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) ?_
    have hE := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence e hP hV
    refine @mateEquivAppIsIsoOfIsEquivalence.{0} _ _ _ _ _ _ _ _ _ _
      (dmStackDerivedPullback e.hom hP hV) hE _ _ _ ?_ _
    exact IsIso.comp_isIso' (by infer_instance) (by infer_instance)
  · refine @Functor.map_isIso _ _ _ _ _ _
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hS hV)) _ ?_
    exact NatIso.hom_app_isIso _ _

end HodgeAtoms.Stack

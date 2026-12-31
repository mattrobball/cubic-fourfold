module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_mate_via_apex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso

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

/-- Invertibility of the comparison is independent of the presentation
of the Cartesian apex. It can be tested on the canonical two-fibre product. -/
theorem nodalCartesianDerivedComparison_isIso_iff
    {U M V S : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom U M} {g : StackInGroupoids.Hom S M}
    {k : StackInGroupoids.Hom V U} {q : StackInGroupoids.Hom V S}
    (sq : TwoCartesianSquareAt π g k q)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hV : IsDeligneMumford V) (hS : IsDeligneMumford S)
    (hP : IsDeligneMumford (twoFibreProductStack π g))
    (A : DerivedCategory.{1} (DifferentialStackModules U)) :
    IsIso (nodalCartesianDerivedComparison sq hU hM hV hS A) ↔
      IsIso ((dmDerivedBaseChangeComparison π g hU hM hS hP).app A) := by
  obtain ⟨e, ep, eq, he⟩ := nodalCartesianMate_viaApex sq hU hM hV hS hP
  rw [he A, etaleDerivedBaseChangeViaApex_eq]
  dsimp only
  rw [etaleBaseChangeMateAt_eq, etaleApexPullbackComparisonAt_eq]
  have cancel {X Y Z W : DerivedCategory.{1} (DifferentialStackModules S)}
      (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) (hb : IsIso b) (hc : IsIso c) :
      IsIso ((a ≫ b) ≫ c) ↔ IsIso a :=
    (isIso_comp_right_iff _ _).trans (isIso_comp_right_iff _ _)
  refine cancel _ _ _ ?_ ?_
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

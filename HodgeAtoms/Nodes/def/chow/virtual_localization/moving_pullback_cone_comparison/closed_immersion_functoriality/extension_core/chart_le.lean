module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.global_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public noncomputable section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
open CochainComplex DerivedCategory
attribute [local instance] smallEtaleHasDerivedCategory
/-- On the refined closed chart the source of the transitivity arrow
is concentrated in degrees at most minus one. -/
theorem coneSpecialization_chartLE {M U S : StackInGroupoids.{0}}
    {p : M.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hS : IsAlgebraicStack S)
    (j : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (A C : RelativeDmCotangentPresentation p)
    {N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))}
    (ca : (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hM hS) ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    {K : CochainComplex (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ℤ}
    (x : Q.obj K ≅ (dmStackDerivedPullback j hM hU).obj (C.cotangentObject hM hS)) :
    (Q.obj K).IsLE (-1) := by
  let e := x ≪≫ (dmStackDerivedPullback j hM hU).mapIso (dmCotangentIdentitySquareIso hM hS p C A)
  have h := (dmStackDerivedPullback_isTriangulated_isLE j hM hU).2 (-1) _ (isLE_of_conormalTruncation ca)
  rw [DerivedCategory.isLE_iff] at h ⊢
  exact fun n hn => (h n hn).of_iso ((homologyFunctor _ n).mapIso e)
end HodgeAtoms.Stack

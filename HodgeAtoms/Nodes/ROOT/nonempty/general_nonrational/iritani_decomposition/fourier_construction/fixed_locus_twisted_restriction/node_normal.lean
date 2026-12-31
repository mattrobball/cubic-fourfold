module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.isZero_ihom_of_isZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import StacksFrontier.Deformation.ToposThickening.TrivializedThickeningComparison
import StacksFrontier.Cotangent.SheavesOfRings.RingedToposTransitivityTriangleDerived
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flf_dual_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_realization
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_character
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Stack

set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
open scoped MonoidalCategory ZeroObject



open CategoryTheory.Sheaf
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option backward.isDefEq.respectTransparency false
/-- At an attached node the dual of the evaluated tangent weight is the
degree-zero normal correction module, extended by zero at all other characters. -/
theorem bigJFixed_node_normal {F : Scheme.{0}} {U T : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (p : StackInGroupoids.Hom U T) (q : StackInGroupoids.Hom T (schemeStack F))
    (ev : StackInGroupoids.Hom U (schemeStack F))
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := (schemeStack F).toSchPseudofunctor)) (p.vcomp q) ev)
    {W : Finset ℤ} (hw : 0 ∉ W) (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (V : W → FiniteLocallyFreeSheaf F) (E : W → StackFiniteLocallyFreeModule (schemeStack F))
    (he : ∀ j, Nonempty (EtaleOf (E j) ≅ (normalChartEtaleModule F).obj (V j).obj)) :
    let κ := fun j : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(j.val • χ))
    let hF := schemeStack_isDeligneMumford F
    let P := fun j => (normalChartEtaleModule F).obj (V j).dual.obj
    let N := Function.extend κ (fun j => stackFiniteLocallyFree_pullback p
      (stackFiniteLocallyFree_pullback q (E j))) (fun _ => stackFiniteLocallyFree_zero U)
    let P' := Function.extend κ (fun j => (dmModulePullback ev hF hU).obj (P j)) (fun _ => 0)
    let R := Function.extend κ (fun j => complexDual ((DerivedCategory.singleFunctor _ 0).obj (P j)))
      (fun _ => complexDual (0 : D[schemeStack F]))
    ∀ i, FLF[P' i] ∧ Nonempty (EtaleOf (N i) ≅ (P' i).dual) ∧
      Nonempty (complexDual ((dmStackDerivedPullback ev hF hU).obj (R i)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (P' i)) := by
  intro κ hF P N P' R i
  have hinj : Function.Injective κ := (bigJFixed_central_character hw χ hχ).1
  by_cases hi : ∃ j, κ j = i
  · obtain ⟨j,rfl⟩ := hi
    simp only [N,P',R,hinj.extend_apply]
    obtain ⟨hp,hn⟩ := bigJFixed_node_evaluation hU hT p q ev c (V j) (E j) (he j)
    exact ⟨dmModulePullback_isFiniteLocallyFree ev hF hU _ hp,hn,
      bigJFixed_node_bidual ev hF hU _ hp⟩
  · simp only [N,P',R,Function.extend,dite_eq_right hi]
    refine ⟨isFiniteLocallyFree_of_isZero.{1,1,1} (R := ringCatSheaf Ret[U]) (isZero_zero _),
      ⟨(bigJFixed_zero_etale U).2.iso (isZero_ihom_of_isZero
        (isZero_zero (DifferentialStackModules U)) (SheafOfModules.unit _))⟩,?_⟩
    let := derivedSheafMonoidalClosedData Ret[schemeStack F]
    let := derivedSheafMonoidalClosedData Ret[U]
    have h0 : IsZero (complexDual (0 : D[schemeStack F])) :=
      isZero_ihom_of_isZero (isZero_zero _) _
    have := dmStackDerivedPullback_additive ev hF hU
    have h1 := (dmStackDerivedPullback ev hF hU).map_isZero h0
    have h2 := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).map_isZero (isZero_zero _)
    exact ⟨(isZero_ihom_of_isZero h1 _).iso h2⟩
end HodgeAtoms.Stack

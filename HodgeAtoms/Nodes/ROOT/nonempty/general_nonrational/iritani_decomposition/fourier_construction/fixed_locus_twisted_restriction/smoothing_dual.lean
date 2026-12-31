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
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
open scoped MonoidalCategory ZeroObject

/-- The ordinary smoothing summand realizes the dual of the tensor of the two
marked lines at the selected weight and the dual of zero elsewhere. -/
theorem bigJFixed_smoothing_dual {G : StackInGroupoids.{0}} (hG : IsDeligneMumford G)
    (D B : StackFiniteLocallyFreeModule G)
    (hD : ∀ x t, (D.pullback x).rank t = 1) (hB : ∀ x t, (B.pullback x).rank t = 1)
    (κ : Fin 1 →₀ ℤ) :
    let S := fun i => if i = κ then stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor D B)
      else stackFiniteLocallyFree_zero G
    let P : (Fin 1 →₀ ℤ) → DifferentialStackModules G :=
      fun i => if i = κ then EtaleOf D ⊗ EtaleOf B else 0
    ∀ i, FLF[P i] ∧ Nonempty (EtaleOf (S i) ≅ (P i).dual) := by
  intro S P i
  by_cases hi : i = κ
  · simp only [S, P, ite_eq_left hi]
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_tensor hG D B
    have t : EtaleOf (stackFiniteLocallyFree_tensor D B) ≅ EtaleOf D ⊗ EtaleOf B :=
      (SheafOfModules.restrictScalars (structureSheafComparison G).hom).mapIso e ≪≫
        (Stacks.SheafOfModules.restrictScalarsCompIso
          (structureSheafComparison G).hom (structureSheafComparison G).inv
          ((structureSheafComparison G).hom ≫ (structureSheafComparison G).inv) rfl _).symm ≪≫
        Stacks.SheafOfModules.restrictScalarsIdIso _ (structureSheafComparison G).hom_inv_id _ ≪≫
        TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing G.toSchPseudofunctor) _ _ ≪≫
        (SheafOfModules.tensorUnderlyingIso (EtaleOf D) (EtaleOf B)).symm
    obtain ⟨d⟩ := stackFiniteLocallyFree_toEtale_dual_iso_of_isDeligneMumford hG
      (stackFiniteLocallyFree_tensor D B)
    have hf := etaleModuleHasRank_comm_isFiniteLocallyFree hG _ 1
      (stackFiniteLocallyFree_tensor_rank_one D B 1 hD hB)
    exact ⟨ObjectProperty.prop_of_iso _ t hf,
      ⟨d ≪≫ SheafOfModules.dualIso (R := structureSheafCommRing G.toSchPseudofunctor) t⟩⟩
  · simp only [S, P, ite_eq_right hi]
    exact ⟨isFiniteLocallyFree_of_isZero.{1,1,1} (R := ringCatSheaf (structureSheafCommRing G.toSchPseudofunctor)) (isZero_zero (DifferentialStackModules G)),
      ⟨(bigJFixed_zero_etale G).2.iso (isZero_ihom_of_isZero
        (isZero_zero (DifferentialStackModules G)) (SheafOfModules.unit _))⟩⟩

end HodgeAtoms

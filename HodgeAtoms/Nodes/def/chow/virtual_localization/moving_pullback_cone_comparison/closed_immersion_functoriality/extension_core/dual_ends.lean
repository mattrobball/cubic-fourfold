module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
theorem coneSpecialization_dualSub {W : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (N : StackFiniteLocallyFreeModule W)
    (P : DifferentialStackModules W)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)) P ∧
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison W).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (𝟙 W.toSchPseudofunctor) N)) ≅ P.dual) := by
  constructor
  · let : HasPullbacks (AlgebraicSpaceEtaleObject W.toSchPseudofunctor) :=
      etaleSite_hasPullbacks W.toSchPseudofunctor
    obtain ⟨q0, hq0, hq0'⟩ :=
      stackFiniteLocallyFree_toEtale_finiteLocalFrames hW (stackFiniteLocallyFree_dual N)
    have : q0.IsLocallyFreeData := hq0
    have : q0.IsFiniteType := hq0'
    have h0 : SheafOfModules.isFiniteLocallyFree (structureSheaf W.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) :=
      ⟨q0.isLocallyFree, q0.isFinitePresentation⟩
    have h1 := restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison W)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) h0
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso ε h1
  · obtain ⟨d⟩ := stackFiniteLocallyFree_toEtale_iso_dual hW N ε
    have := stackFiniteLocallyFree_etalePullbackComparison_iso (𝟙 W.toSchPseudofunctor) hW hW N
    exact ⟨(asIso (stackFiniteLocallyFree_etalePullbackComparison
      (𝟙 W.toSchPseudofunctor) hW hW N)).symm ≪≫
      (dmModulePullbackId hW).app _ ≪≫ d⟩

@[blueprint "HodgeAtoms.coneSpecialization_dualQuotient"]
theorem coneSpecialization_dualQuotient {W M : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
    (w : StackInGroupoids.Hom W M) (N : StackFiniteLocallyFreeModule M)
    (P : DifferentialStackModules M)
    (hP : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) P)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison M).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.dual) :
    let F := Sheaf.modulePullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w hM hW)
    let m := Sheaf.modulePullbackMonoidal (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w hM hW)
    ∃ q : (SheafOfModules.restrictScalars (structureSheafComparison W).hom).obj
       (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback w N)) ≅ (F.obj P).dual,
      stackFiniteLocallyFree_etalePullbackComparison w hM hW N ≫ q.hom =
        F.map ε.hom ≫ monoidalInternalDualComparison F P := by
  intro F inst
  have : IsIso (TauCeti.dualTensorIhom P) :=
    isIso_dualTensorIhom_of_isFiniteLocallyFree (structureSheafCommRing M.toSchPseudofunctor) P hP
  let : ExactPairing P.dual P := TauCeti.exactPairingOfIsIsoDualTensorIhom
  have := monoidalInternalDualComparison_isIso F P P.dual
  have := stackFiniteLocallyFree_etalePullbackComparison_iso w hM hW N
  refine ⟨(asIso (stackFiniteLocallyFree_etalePullbackComparison w hM hW N)).symm ≪≫
    F.mapIso ε ≪≫ asIso (monoidalInternalDualComparison F P), ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Functor.mapIso_hom,
    IsIso.hom_inv_id_assoc]
end HodgeAtoms

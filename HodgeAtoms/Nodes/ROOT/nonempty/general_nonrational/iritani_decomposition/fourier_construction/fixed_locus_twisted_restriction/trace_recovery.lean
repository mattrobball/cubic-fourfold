module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose_single_pairing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.abstract_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bundle_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

set_option backward.isDefEq.respectTransparency false in
/-- Trace recovery with the duality map specified on the nose, so that
the same map can also carry an action on sections. -/
theorem bigJFixed_trace_recovery
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {V H A N : D[U]} {K : D[M]} (hV : IsBundleComplex V)
    (b : A ≅ complexDual V) (d : A ⟶ N)
    (c : (dmStackDerivedPullback π hM hU).obj K ⟶ N) [IsIso c]
    (τ : (R*(π,hM,hU)).obj H ⟶ 𝟙_ D[M])
    [hv : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 V K)]
    [hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K)]
    [hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj V))] :
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[U])
    letI : (ringedToposTotalLeftPullback (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
    IsIso (traceDualityMorphism (adj(π,hM,hU)) (traceEvalPair V H) τ) →
    ∃ l : (R*(π,hM,hU)).obj (A ⊗ H) ≅ complexDual ((R*(π,hM,hU)).obj V),
      l.hom = (R*(π,hM,hU)).map (b.hom ▷ H) ≫
        traceDualityMorphism (adj(π,hM,hU)) (traceEvalPair V H) τ ∧
      (b.hom ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
        @inv _ _ _ _ (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) hχ ≫
        (dmStackDerivedPullback π hM hU).map l.inv) ≫
          (dmStackDerivedPullback π hM hU).map
            (universalCotangentMorphismComposite π hU hM A H N K d c τ) = d ≫ inv c := by
  let clM := derivedSheafMonoidalClosedData (Ret[M])
  let clU := derivedSheafMonoidalClosedData (Ret[U])
  let L := dmStackDerivedPullback π hM hU
  let R := R*(π,hM,hU)
  let br : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
  let br' : (ringedToposTotalLeftPullback (Ret[M]) (Ret[U]) (inducedEtaleRingedToposMorphism π hM hU)).Braided := br
  intro hi
  obtain ⟨B,⟨pair⟩⟩ := mapDualBundlePair hV
  let l := R.map (b.hom ▷ H) ≫ traceDualityMorphism (adj(π,hM,hU)) (traceEvalPair V H) τ
  have hl : IsIso l := by unfold l; infer_instance
  refine ⟨asIso l, rfl, ?_⟩
  have he : dualPullback hM hU π (R.obj V) = monoidalInternalDualComparison L (R.obj V) := by
    rw [dualPullback_eq, monoidalInternalDualComparison_eq]
  have hχ' : IsIso (monoidalInternalDualComparison L (R.obj V)) := he ▸ hχ
  have h := @traceKernel_abstract_identity D[M] D[U] _ _ _ _ _ _ clM clU L br R
    (adj(π,hM,hU)) V H A B pair K (𝟙_ D[M]) τ (𝟙 _) b.hom (Iso.isIso_hom b)
    (d ≫ inv c) hχ' hv hp l hl (by unfold l; rw [(ihom (R.obj V)).map_id, Category.comp_id])
  rw [Category.comp_id] at h
  simp only [universalCotangentMorphismComposite_def, complexDualMap_eq]
  have hh : inv (dualPullback hM hU π (R.obj V)) = inv (monoidalInternalDualComparison L (R.obj V)) := by
    exact congrArg (fun x => x.inv) (show asIso (dualPullback hM hU π (R.obj V)) = asIso (monoidalInternalDualComparison L (R.obj V)) from Iso.ext he)
  erw [hh]
  exact h
end HodgeAtoms.Stack

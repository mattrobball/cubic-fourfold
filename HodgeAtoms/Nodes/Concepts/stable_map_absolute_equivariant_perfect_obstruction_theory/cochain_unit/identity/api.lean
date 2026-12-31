module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit.basic
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit.paste
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.identity_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] dmModulePullback_additive
local notation "ccShape" => ComplexShape.up ℤ

unseal dmModulePullback in
/-- The identity comparison of module pullback is the one of the étale ringed topos. -/
theorem dmModulePullbackId_eq_etale {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z) :
    dmModulePullbackId hZ =
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso Z hZ) ≪≫
        Sheaf.modulePullbackIdIso (structureSheafCommRing Z.toSchPseudofunctor) :=
  eq_modulePullbackIdIso_of_mate
    (inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)
    (etaleRingedToposIdentityIso Z hZ)
    (dmModulePullbackId hZ)
    (dmModulePullbackId_exists hZ).choose_spec.2

unseal dmModulePullback in
/-- On complexes the derived identity comparison is the termwise one. -/
theorem dmCochainComparisonId {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    ∃ r : ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX
        hX).mapHomologicalComplex ccShape).obj C ⟶ C,
      (∀ n : ℤ, r.f n = (dmModulePullbackId hX).hom.app (C.X n)) ∧
      (dmDerivedPullbackIdentityIso X hX).hom.app (DerivedCategory.Q.obj C) =
        (dmCochainPullbackComparison (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
          hX hX).app C ≫ DerivedCategory.Q.map r := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism
    (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX
  have hF := Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 (R := R) (S := R) φ
  have hI := Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 (R := R) (S := R)
    (Sheaf.RingedToposMorphism.id R)
  let := hF.choose
  let := hI.choose
  let := hF.choose_spec
  let := hI.choose_spec
  refine ⟨(NatIso.mapHomologicalComplex (dmModulePullbackId hX) ccShape).hom.app C ≫
    (Functor.mapHomologicalComplexIdIso _ ccShape).hom.app C, ?_, ?_⟩
  · intro n
    exact Category.comp_id _
  · have H := ringedToposPullbackCochainComparison_two_identity.{u + 1} R φ
      (etaleRingedToposIdentityIso X hX) C
    rw [← DerivedCategory.Q.map_comp, ← Category.assoc, cochainNatIsoTrans] at H
    rw [dmModulePullbackId_eq_etale, dmDerivedPullbackIdentityIso_eq]
    exact H

end HodgeAtoms

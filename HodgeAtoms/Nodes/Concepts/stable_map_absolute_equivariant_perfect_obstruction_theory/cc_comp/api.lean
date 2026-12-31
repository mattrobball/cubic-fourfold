module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_composite
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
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
/-- The comparison is invertible for flat representable morphisms. -/
theorem dmCochainComparisonFlat {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hp : IsRepresentableWith (HoldsViaSome @Flat) p) :
    IsIso (dmCochainPullbackComparison p hX hY) := by
  have ⟨hL, hR⟩ := representableFlat_modulePullback_exact _ hX hY hp
  unfold dmCochainPullbackComparison
  exact exactPullbackCochainComparison_isIso _ _ _

unseal dmModulePullback in
/-- Localization compares successive pullbacks compatibly with composition. -/
theorem dmCochainComparisonComp {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (p : StackInGroupoids.Hom Y X) (f : StackInGroupoids.Hom Z Y)
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    (dmDerivedPullbackCompIso p f hX hY hZ).hom.app (DerivedCategory.Q.obj C) ≫
      (dmStackDerivedPullback f hY hZ).map ((dmCochainPullbackComparison p hX hY).app C) ≫
      (dmCochainPullbackComparison f hY hZ).app
        (((dmModulePullback p hX hY).mapHomologicalComplex ccShape).obj C) =
    (dmCochainPullbackComparison (f.vcomp p) hX hZ).app C ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (dmModulePullbackComp f p hZ hY hX) ccShape).inv.app C) := by
  let F := inducedEtaleRingedToposMorphism p hX hY
  let G := inducedEtaleRingedToposMorphism f hY hZ
  let GF := inducedEtaleRingedToposMorphism (f.vcomp p) hX hZ
  let FG := Sheaf.RingedToposMorphism.comp F G
  have hF := Sheaf.ringedToposTotalLeftPullback_coherence.{u+1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor) (S := structureSheafCommRing Y.toSchPseudofunctor) F
  have hG := Sheaf.ringedToposTotalLeftPullback_coherence.{u+1}.2.1
    (R := structureSheafCommRing Y.toSchPseudofunctor) (S := structureSheafCommRing Z.toSchPseudofunctor) G
  have hFG := Sheaf.ringedToposTotalLeftPullback_coherence.{u+1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor) (S := structureSheafCommRing Z.toSchPseudofunctor) FG
  have hGF := Sheaf.ringedToposTotalLeftPullback_coherence.{u+1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor) (S := structureSheafCommRing Z.toSchPseudofunctor) GF
  let := hF.choose
  let := hG.choose
  let := hFG.choose
  let := hGF.choose
  let := hF.choose_spec
  let := hG.choose_spec
  let := hFG.choose_spec
  let := hGF.choose_spec
  let t := etaleRingedToposCompositionIso p f hX hY hZ
  rw [dmModulePullbackComp_eq_etaleModuleCompIso, etaleModuleCompIso_eq, dmDerivedPullbackCompIso_eq]
  exact actionCochainComparisonComp.{u+1} F G GF t C

end HodgeAtoms

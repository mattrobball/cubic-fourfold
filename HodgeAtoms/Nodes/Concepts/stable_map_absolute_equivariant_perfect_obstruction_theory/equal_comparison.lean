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
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.comparison_unique
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Normalization eliminates any choice when changing equal stack maps. -/
theorem actionEqualHomologyComparison
    {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {p a : StackInGroupoids.Hom Y X} (e : p = a)
    (K : DerivedCategory (DifferentialStackModules X)) (j : ℤ)
    (ep : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙ dmModulePullback p hX hY ≅
        dmStackDerivedPullback p hX hY ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Y) j)
    (hp : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism p hX hY) j
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep))
    (ea : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙ dmModulePullback a hX hY ≅
        dmStackDerivedPullback a hX hY ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Y) j)
    (ha : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism a hX hY) j
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ea))
    :
    (dmModulePullbackCongr hX hY e).hom.app ((DerivedCategory.homologyFunctor _ j).obj K) ≫
      ea.hom.app K = ep.hom.app K ≫ (DerivedCategory.homologyFunctor _ j).map
        (dmStackDerivedPullbackEqualityAppIso p a e hX hY K).hom := by
  subst a
  have heq : ep = ea := by
    have he := @isDerivedPullbackHomologyComparison_unique.{1}
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha
    simpa only [eq_mp_eq_cast, cast_inj] using he
  subst ea
  rw [dmModulePullbackCongr_def, dmStackDerivedPullbackEqualityAppIso_rfl]
  simp

end HodgeAtoms

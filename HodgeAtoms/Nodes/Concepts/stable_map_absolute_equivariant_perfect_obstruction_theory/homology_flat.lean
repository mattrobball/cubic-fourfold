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
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An exact pullback has a normalized homology comparison. -/
theorem actionFlatHomologyIso
    {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (p : StackInGroupoids.Hom Y X)
    (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p) (j : ℤ) :
    ∃ e : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙ dmModulePullback p hX hY ≅
        dmStackDerivedPullback p hX hY ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Y) j,
      IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism p hX hY) j
        (by simpa only [dmModulePullback, dmStackDerivedPullback] using e) := by
  obtain ⟨hl,hc⟩ := representableFlat_modulePullback_exact p hX hY hp
  obtain ⟨raw, hr⟩ := exact_pullback_homology_comparison (inducedEtaleRingedToposMorphism p hX hY) j
  let e : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙ dmModulePullback p hX hY ≅
      dmStackDerivedPullback p hX hY ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Y) j := by
    rw [dmModulePullback_def]
    exact raw
  refine ⟨e, ?_⟩
  have heq : (by simpa only [dmModulePullback, dmStackDerivedPullback] using e) = raw := by
    apply heq_iff_eq.mp
    simp only [eq_mp_eq_cast]
    exact (cast_heq _ e).trans (cast_heq _ raw)
  rw [heq]
  exact hr

end HodgeAtoms

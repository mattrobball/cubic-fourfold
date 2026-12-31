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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equal_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison_paste
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Homology intertwines the two composition comparisons around a square. -/
theorem actionPullbackHomologySquare
    {X Y Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {f : StackInGroupoids.Hom Z Y} {p : StackInGroupoids.Hom Y X}
    {g : StackInGroupoids.Hom Z Y} {a : StackInGroupoids.Hom Y X}
    (comm : f.vcomp p = g.vcomp a)
    (K : DerivedCategory (DifferentialStackModules X)) (j : ℤ)
    (ep : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙ dmModulePullback p hX hY ≅
        dmStackDerivedPullback p hX hY ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Y) j)
    (hp : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism p hX hY) j
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep))
    (ea : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙ dmModulePullback a hX hY ≅
        dmStackDerivedPullback a hX hY ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Y) j)
    (ha : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism a hX hY) j
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ea))
    (ef : DerivedCategory.homologyFunctor (DifferentialStackModules Y) j ⋙ dmModulePullback f hY hZ ≅
        dmStackDerivedPullback f hY hZ ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Z) j)
    (hf : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism f hY hZ) j
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ef))
    (eg : DerivedCategory.homologyFunctor (DifferentialStackModules Y) j ⋙ dmModulePullback g hY hZ ≅
        dmStackDerivedPullback g hY hZ ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Z) j)
    (hg : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism g hY hZ) j
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using eg))
    :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z) j
    let N := (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).obj K
    let u := (dmStackDerivedPullback p hX hY).obj K
    let v := (dmStackDerivedPullback a hX hY).obj K
    let l := (dmModulePullback f hY hZ).map (ep.hom.app K) ≫ ef.hom.app u
    let r := (dmModulePullback g hY hZ).map (ea.hom.app K) ≫ eg.hom.app v
    (dmModulePullbackSquare hZ hY hY hX f p g a comm).hom.app N ≫ r =
      l ≫ H.map (dmDerivedPullbackSquareIso hX hY hY hZ comm K).hom := by
  intro H N u v l r
  have left := actionCompositeHomologyComparison hX hY hZ f p K j ep hp ef hf
  have right := actionCompositeHomologyComparison hX hY hZ g a K j ea ha eg hg
  have he := actionEqualHomologyComparison hX hZ comm K j left.choose left.choose_spec.1
    right.choose right.choose_spec.1
  refine actionSquareComparisonPaste H
    ((dmDerivedPullbackCompIso p f hX hY hZ).app K)
    ((dmDerivedPullbackCompIso a g hX hY hZ).app K)
    (dmStackDerivedPullbackEqualityAppIso _ _ comm hX hZ K)
    (dmDerivedPullbackSquareIso hX hY hY hZ comm K)
    ((dmModulePullbackComp f p hZ hY hX).app N)
    ((dmModulePullbackComp g a hZ hY hX).app N)
    ((dmModulePullbackCongr hX hZ comm).app N) _ l r
    (left.choose.hom.app K) (right.choose.hom.app K)
    (dmDerivedPullbackSquareIso_hom hX hY hY hZ comm K) ?_ left.choose_spec.2 right.choose_spec.2 he
  rw [dmModulePullbackSquare_def]
  rfl

end HodgeAtoms

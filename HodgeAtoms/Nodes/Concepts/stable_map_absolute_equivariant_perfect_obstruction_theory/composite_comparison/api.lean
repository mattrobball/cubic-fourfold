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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.normalized_composite
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

unseal dmModulePullback in
/-- Normalize homology transport along a composite of two pullbacks. -/
theorem actionCompositeHomologyComparison
    {X Y Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Z Y) (p : StackInGroupoids.Hom Y X)
    (K : DerivedCategory (DifferentialStackModules X)) (j : ℤ)
    (ep : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙ dmModulePullback p hX hY ≅
        dmStackDerivedPullback p hX hY ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Y) j)
    (hp : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism p hX hY) j
      (by refine Eq.mp ?_ ep; simp only [dmModulePullback, dmStackDerivedPullback]))
    (ef : DerivedCategory.homologyFunctor (DifferentialStackModules Y) j ⋙ dmModulePullback f hY hZ ≅
        dmStackDerivedPullback f hY hZ ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules Z) j)
    (hf : IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism f hY hZ) j
      (by refine Eq.mp ?_ ef; simp only [dmModulePullback, dmStackDerivedPullback]))
    :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z) j
    let N := (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).obj K
    let u := (dmStackDerivedPullback p hX hY).obj K
    let l := (dmModulePullback f hY hZ).map (ep.hom.app K) ≫ ef.hom.app u
    ∃ e : DerivedCategory.homologyFunctor (DifferentialStackModules X) j ⋙
        dmModulePullback (f.vcomp p) hX hZ ≅ dmStackDerivedPullback (f.vcomp p) hX hZ ⋙ H,
      IsDerivedPullbackHomologyComparison.{1} (inducedEtaleRingedToposMorphism (f.vcomp p) hX hZ) j
        (by refine Eq.mp ?_ e; simp only [H, dmModulePullback, dmStackDerivedPullback]) ∧
      l = (dmModulePullbackComp f p hZ hY hX).hom.app N ≫ e.hom.app K ≫
        H.map ((dmDerivedPullbackCompIso p f hX hY hZ).hom.app K) := by
  intro H N u l
  let F := inducedEtaleRingedToposMorphism p hX hY
  let G := inducedEtaleRingedToposMorphism f hY hZ
  let GF := inducedEtaleRingedToposMorphism (f.vcomp p) hX hZ
  let FG := Sheaf.RingedToposMorphism.comp F G
  have hF := ringedToposTotalLeftPullback_coherence.{1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor) (S := structureSheafCommRing Y.toSchPseudofunctor) F
  have hG := ringedToposTotalLeftPullback_coherence.{1}.2.1
    (R := structureSheafCommRing Y.toSchPseudofunctor) (S := structureSheafCommRing Z.toSchPseudofunctor) G
  have hFG := ringedToposTotalLeftPullback_coherence.{1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor) (S := structureSheafCommRing Z.toSchPseudofunctor) FG
  have hGF := ringedToposTotalLeftPullback_coherence.{1}.2.1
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
  have c := normalizedRingedPullbackComp.{1} F G GF t j ep hp ef hf
  refine ⟨c.choose, c.choose_spec.1, ?_⟩
  rw [dmModulePullbackComp_eq_etaleModuleCompIso, etaleModuleCompIso_eq, dmDerivedPullbackCompIso_eq]
  exact c.choose_spec.2 K

end HodgeAtoms

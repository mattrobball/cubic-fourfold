module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A presheaf open immersion from a scheme, read as a morphism of stacks into an
algebraic-space stack, is a representable open immersion of stacks.
Step of `genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "representable_open_immersion_of_presheaf_hom"]
theorem representableOpenImmersion_ofPresheafHom
    {B : Scheme.{u}} {M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {j : yoneda.obj B ⟶ M.obj}
    (hj : (@IsOpenImmersion).presheaf j) :
    representableOpenImmersion (ofAlgSpace M).toSchPseudofunctor
      (schemeStack B).toSchPseudofunctor (ofPresheafHom j) := by
  apply (representableOpenImmersion_iff _).2
  refine ⟨(schemeStack B).isGroupoid, (ofAlgSpace M).isGroupoid, ?_⟩
  intro T t
  classical
  obtain ⟨W, snd, fst, hpull⟩ := hj.rep (homOfStrongTrans t)
  have hopen : IsOpenImmersion snd := hj.property _ fst snd hpull
  let m : StackInGroupoids.Hom
      (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj B))
      (ofAlgSpace M) :=
    ofPresheafHom j
  let p₁ : yoneda.obj W ⟶
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj B).obj := fst
  let p₂ : yoneda.obj W ⟶ yoneda.obj T := yoneda.map snd
  have hp : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t) := hpull
  have hP : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace (yoneda.obj W) := by
    simpa only [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_obj_obj] using
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj W).property
  obtain ⟨R, eEq, hbase⟩ := exists_spaceRep_toBase_eq
    (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj B) (Y := M) (m := m)
    (T := T) (t := t) (P := yoneda.obj W)
    (hP := hP) (p₁ := p₁) (p₂ := p₂) hp
  refine ⟨R, W, eqToIso eEq, ?_⟩
  have hproj : yoneda.preimage ((eqToIso eEq).inv ≫ R.toBase) = snd := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, hbase]
    simp [p₂]
  exact hproj.symm ▸ hopen

end HodgeAtoms.Stack

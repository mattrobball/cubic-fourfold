module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.Topology.Sober
import Mathlib.Topology.Irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step 2 of s2: a point of an étale atlas of an integral closed substack mapping to its
generic point is generic in its irreducible component of the atlas. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_chart_s2_generic"]
theorem flat_pullback_normalized_divisor_component_vertical_chart_s2_generic
    {B : Scheme.{u}} [QuasiSeparatedSpace B] (S : StackOver B)
    (_hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (D : IntegralClosedSubstack S)
    (ZV : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack ZV) D.W.toStack)
    (htEt : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (zV : ZV)
    (hzV : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t zV) Set.univ) :
    ∃ C ∈ irreducibleComponents ZV, IsGenericPoint zV C := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.W.toStack
  obtain ⟨C, hC, hCsub⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {zV} isIrreducible_singleton
  have hzVC : zV ∈ C := hCsub (Set.mem_singleton zV)
  obtain ⟨z', hz'gen⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  have hsp : z' ⤳ zV := by
    rw [specializes_iff_mem_closure, hz'gen.def]
    exact hzVC
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨htEt.1, htEt.2.1, fun T u => ?_⟩
    obtain ⟨R, π, hπ⟩ := htEt.2.2 T u
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas D.W.toStack.toSchPseudofunctor := ⟨ZV, t, hSm, htSurj⟩
  have hcont : @Continuous ZV (dmFiniteTypeProperStacks.points D.W.toStack) _
      (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t) :=
    smoothAtlas_pointOfScheme_continuous D.W.toStack A
  have hsp' : dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t z' ⤳
      dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t zV :=
    hsp.map hcont
  have hgen' : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t z') Set.univ := by
    have h1 := specializes_iff_mem_closure.mp hsp'
    have h2 : closure ({dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t zV} :
        Set (dmFiniteTypeProperStacks.points D.W.toStack)) ⊆
        closure {dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t z'} :=
      closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : closure ({dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t zV} :
        Set (dmFiniteTypeProperStacks.points D.W.toStack)) = Set.univ := hzV.def
    show closure {dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV t z'} = Set.univ
    refine Set.eq_univ_of_forall fun y => h2 ?_
    rw [h3]
    exact Set.mem_univ y
  have hgen'_of : IsGenericPoint (StackPoints.ofScheme t z') Set.univ := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact hgen'
  have hgenV_of : IsGenericPoint (StackPoints.ofScheme t zV) Set.univ := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact hzV
  have heq : StackPoints.ofScheme t z' = StackPoints.ofScheme t zV :=
    integralSubstack_genericPoint_eq S D t z' hgen'_of t zV hgenV_of
  have hzz : z' = zV :=
    etaleChart_eq_of_specializes_of_map_eq (D.W.toStackOver S)
      ⟨closedSubstack_is_delignemumford S D, closedSubstack_is_separated S D,
        closedSubstack_is_finite_type S D⟩
      t htEt z' zV hsp heq
  refine ⟨C, hC, ?_⟩
  rw [← hzz]
  exact hz'gen

end HodgeAtoms.Stack

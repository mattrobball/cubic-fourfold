module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Properties

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.generic_fibre_basis_open_unique_dense

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A nonempty reduced affine scheme chart, representably étale over an integral
Deligne–Mumford stack, has a nonempty affine open subscheme which is integral. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.integral_affine_open_of_reduced_etale_chart"]
theorem exists_integral_affine_open_of_reduced_etale_chart
    {B : Scheme.{u}} {X : StackOver B}
    (hX : IntegralClosedSubstack X)
    (hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : X.X.toSchPseudofunctor.obj T), hX.W.objects.prop T x)
    {D : Scheme.{u}} [IsAffine D] [IsReduced D] [Nonempty D]
    (t : StackInGroupoids.Hom (schemeStack D) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    ∃ U : D.Opens, IsAffineOpen U ∧ (U : Set D).Nonempty ∧ IsIntegral U.toScheme := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points hX.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology hX.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have htop : hX.W.objects.prop = ⊤ := by
    funext T x
    apply propext
    exact ⟨fun _ => trivial, fun _ => hall T x⟩
  have hsurj : Function.Surjective hX.W.pointsMap :=
    ClosedSubstack.pointsMap_surjective_of_objects_top hX.W htop
  have hembed := ClosedSubstack.pointsMap_embedding hX.W
  obtain ⟨η, hη⟩ := integral_points_generic hX
  have hgen : IsGenericPoint (hX.W.pointsMap η) (Set.univ : Set (StackPoints X.X)) := by
    have himg :=
      hη.image (f := hX.W.pointsMap) hembed.continuous
    rw [Set.image_univ, hsurj.range_eq, closure_univ] at himg
    exact himg
  have hopen : IsOpenMap (StackPoints.ofScheme t) := etaleChart_isOpenMap t ht
  have hDM : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X :=
    ⟨hX.isDeligneMumford, hX.isSeparated, hX.isFiniteType⟩
  have hfinTop : {u : D | u ∈ (⊤ : D.Opens) ∧ StackPoints.ofScheme t u =
      hX.W.pointsMap η}.Finite :=
    etaleAtlas_fibre_inter_finite X hDM t ht ⊤ isCompact_univ (hX.W.pointsMap η)
  have hfin : ((StackPoints.ofScheme t) ⁻¹' {hX.W.pointsMap η}).Finite := by
    refine Set.Finite.subset hfinTop ?_
    intro u hu
    refine ⟨TopologicalSpace.Opens.mem_top u, ?_⟩
    exact hu
  obtain ⟨Uset, hUmem, hrest⟩ :=
    HodgeAtoms.exists_basis_open_unique_generic_fibre_dense
      (hℬ := D.isBasis_affineOpens) (f := StackPoints.ofScheme t) hopen hgen hfin
  obtain ⟨p, hp, -, -, -, hpre⟩ := hrest
  obtain ⟨U, hUaff, hEq⟩ := hUmem
  have hne : (U : Set D).Nonempty := ⟨p, hEq ▸ hp⟩
  have hpreU : IsPreirreducible (U : Set D) := hEq ▸ hpre
  have hIrr : IsIrreducible (U : Set D) := ⟨hne, hpreU⟩
  have hred : IsReduced (Scheme.Opens.toScheme U) :=
    isReduced_of_isOpenImmersion (Scheme.Opens.ι U)
  have hirr : IrreducibleSpace (Scheme.Opens.toScheme U) := by
    refine (irreducibleSpace_def _).2 ?_
    have hpreim := hIrr.preimage (Scheme.Opens.ι U).isOpenEmbedding (by
      obtain ⟨y, hy⟩ := hIrr.nonempty
      exact ⟨y, hy, (Scheme.Opens.range_ι U).symm.subset hy⟩)
    have huniv : (Scheme.Opens.ι U).base ⁻¹' (U : Set D) = Set.univ := by
      rw [← Set.preimage_range (Scheme.Opens.ι U).base, Scheme.Opens.range_ι]
    rwa [huniv] at hpreim
  exact ⟨U, hUaff, hne,
    @isIntegral_of_irreducibleSpace_of_isReduced (Scheme.Opens.toScheme U) hred hirr⟩

end HodgeAtoms.Stack

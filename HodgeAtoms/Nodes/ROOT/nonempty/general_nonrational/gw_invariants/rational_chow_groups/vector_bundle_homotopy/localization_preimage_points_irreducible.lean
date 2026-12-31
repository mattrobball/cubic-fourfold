module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_open_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The point space of the scheme-theoretic inverse image of an integral closed substack
`W̄` along a complementary open inclusion is irreducible: it is the nonempty open part of
the irreducible point space of `W̄` cut out by the open inclusion (nonempty because the
integral `W` lies in it), and a nonempty open part of an irreducible space is irreducible. -/
@[blueprint "localization_preimage_points_irreducible"]
theorem localizationPreimagePointsIrreducible {B : Scheme.{u}} (X : StackOver B)
    (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (hcont : IsContainedInInverseImage (Z₀.openComplement X).2.left Wbar.W W.W) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack) :=
      dmFiniteTypeProperStacks.pointsTopology
        (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack
    IrreducibleSpace (dmFiniteTypeProperStacks.points
        (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack) :=
    dmFiniteTypeProperStacks.pointsTopology
      (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (Z₀.openComplement X).1.X) :=
    dmFiniteTypeProperStacks.pointsTopology (Z₀.openComplement X).1.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (StackOver.toOver (Z₀.openComplement X).1).left) :=
    dmFiniteTypeProperStacks.pointsTopology (StackOver.toOver (Z₀.openComplement X).1).left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wbar.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Wbar.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points Wbar.W.toStack) :=
    Wbar.irreducible
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    W.irreducible
  have hrange : Set.range (Wbar.W.inverseImage (Z₀.openComplement X).2.left).pointsMap =
      stackPointsMap (Z₀.openComplement X).2.left ⁻¹' Set.range Wbar.W.pointsMap := by
    ext q
    induction q using Quot.ind with
    | _ a =>
      obtain ⟨S, hS, x⟩ := a
      constructor
      · rintro ⟨p, hp⟩
        induction p using Quot.ind with
        | _ b =>
          obtain ⟨S', hS', y⟩ := b
          have hxV : (Wbar.W.inverseImage (Z₀.openComplement X).2.left).objects.prop
              ⟨op S⟩ x :=
            (Wbar.W.inverseImage (Z₀.openComplement X).2.left).mem_of_points_eq
              ⟨S, hS, x⟩ ⟨S', hS', y.obj⟩ hp.symm y.property
          have hjx : Wbar.W.objects.prop ⟨op S⟩
              (((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x) :=
            (ClosedSubstack.mem_inverseImage_iff Wbar.W (Z₀.openComplement X).2.left
              ⟨op S⟩ x).mp hxV
          refine ⟨Quot.mk _ ⟨S, hS,
            ⟨((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x, hjx⟩⟩, ?_⟩
          exact (show Wbar.W.pointsMap (Quot.mk _ ⟨S, hS,
              ⟨((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x, hjx⟩⟩ :
              dmFiniteTypeProperStacks.points Wbar.W.toStack) =
            (Quot.mk _ ⟨S, hS,
              ((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x⟩ :
              dmFiniteTypeProperStacks.points X.X) from rfl).trans
            (stackPointsMap_mk (Z₀.openComplement X).2.left S hS x).symm
      · rintro ⟨p', hp'⟩
        induction p' using Quot.ind with
        | _ b' =>
          obtain ⟨S', hS', z⟩ := b'
          have hEq : (show dmFiniteTypeProperStacks.points X.X from
                Quot.mk _ ⟨S, hS,
                  ((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x⟩) =
              (show dmFiniteTypeProperStacks.points X.X from
                Quot.mk _ ⟨S', hS', z.obj⟩) :=
            (stackPointsMap_mk (Z₀.openComplement X).2.left S hS x).symm.trans hp'.symm
          have hjx : Wbar.W.objects.prop ⟨op S⟩
              (((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x) :=
            Wbar.W.mem_of_points_eq
              ⟨S, hS, ((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x⟩
              ⟨S', hS', z.obj⟩ hEq z.property
          have hxV : (Wbar.W.inverseImage (Z₀.openComplement X).2.left).objects.prop
              ⟨op S⟩ x :=
            (ClosedSubstack.mem_inverseImage_iff Wbar.W (Z₀.openComplement X).2.left
              ⟨op S⟩ x).mpr hjx
          exact ⟨Quot.mk _ ⟨S, hS, ⟨x, hxV⟩⟩, rfl⟩
  have hne : (Set.range Wbar.W.pointsMap ∩
      Set.range (stackPointsMap (Z₀.openComplement X).2.left)).Nonempty := by
    obtain ⟨p0⟩ : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) := inferInstance
    induction p0 using Quot.ind with
    | _ a =>
      obtain ⟨S, hS, x⟩ := a
      refine ⟨stackPointsMap (Z₀.openComplement X).2.left
        (W.W.pointsMap (Quot.mk _ ⟨S, hS, x⟩ :
          dmFiniteTypeProperStacks.points W.W.toStack)), ?_, ?_⟩
      · refine ⟨Quot.mk _ ⟨S, hS,
          ⟨((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x.obj,
            isContainedInInverseImage_apply hcont ⟨op S⟩ x.obj x.property⟩⟩, ?_⟩
        show Wbar.W.pointsMap _ =
          stackPointsMap (Z₀.openComplement X).2.left
            (W.W.pointsMap (Quot.mk _ ⟨S, hS, x⟩ :
              dmFiniteTypeProperStacks.points W.W.toStack))
        rw [show W.W.pointsMap (Quot.mk _ ⟨S, hS, x⟩ :
            dmFiniteTypeProperStacks.points W.W.toStack) =
          (Quot.mk _ ⟨S, hS, x.obj⟩ :
            dmFiniteTypeProperStacks.points (StackOver.toOver (Z₀.openComplement X).1).left)
            from rfl]
        exact (show Wbar.W.pointsMap (Quot.mk _ ⟨S, hS,
            ⟨((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x.obj,
              isContainedInInverseImage_apply hcont ⟨op S⟩ x.obj x.property⟩⟩ :
            dmFiniteTypeProperStacks.points Wbar.W.toStack) =
          (Quot.mk _ ⟨S, hS,
            ((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x.obj⟩ :
            dmFiniteTypeProperStacks.points X.X) from rfl).trans
          (stackPointsMap_mk (Z₀.openComplement X).2.left S hS x.obj).symm
      · exact ⟨_, rfl⟩
  have hTirr : IsIrreducible (Set.range Wbar.W.pointsMap) := by
    have hcont' : Continuous Wbar.W.pointsMap :=
      Wbar.W.pointsMap_embedding.continuous
    have himg := (IrreducibleSpace.isIrreducible_univ
      (dmFiniteTypeProperStacks.points Wbar.W.toStack)).image Wbar.W.pointsMap
      hcont'.continuousOn
    simpa using himg
  have hpre : IsIrreducible
      (stackPointsMap (Z₀.openComplement X).2.left ⁻¹' Set.range Wbar.W.pointsMap) :=
    hTirr.preimage (openComplementPointsMap_isOpenEmbedding X Z₀) hne
  have hemb := (Wbar.W.inverseImage (Z₀.openComplement X).2.left).pointsMap_embedding
  refine
    { toPreirreducibleSpace := ⟨fun U V hU hV ⟨p₁, _, hp₁⟩ ⟨p₂, _, hp₂⟩ => ?_⟩
      toNonempty := ?_ }
  · rw [hemb.isInducing.isOpen_iff] at hU hV
    obtain ⟨U', hU', rfl⟩ := hU
    obtain ⟨V', hV', rfl⟩ := hV
    have hTU : ((stackPointsMap (Z₀.openComplement X).2.left ⁻¹'
        Set.range Wbar.W.pointsMap) ∩ U').Nonempty :=
      ⟨(Wbar.W.inverseImage (Z₀.openComplement X).2.left).pointsMap p₁,
        hrange ▸ ⟨p₁, rfl⟩, hp₁⟩
    have hTV : ((stackPointsMap (Z₀.openComplement X).2.left ⁻¹'
        Set.range Wbar.W.pointsMap) ∩ V').Nonempty :=
      ⟨(Wbar.W.inverseImage (Z₀.openComplement X).2.left).pointsMap p₂,
        hrange ▸ ⟨p₂, rfl⟩, hp₂⟩
    obtain ⟨q, hqT, hqU, hqV⟩ := hpre.isPreirreducible U' V' hU' hV' hTU hTV
    rw [← hrange] at hqT
    obtain ⟨p, rfl⟩ := hqT
    exact ⟨p, trivial, hqU, hqV⟩
  · obtain ⟨q, hq⟩ := hpre.nonempty
    rw [← hrange] at hq
    obtain ⟨p, _⟩ := hq
    exact ⟨p⟩

end HodgeAtoms.Stack

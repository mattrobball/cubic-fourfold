module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The normalization morphism over a separated Noetherian scheme is proper and
has dense image on field points. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.normalization_proper_dense"]
theorem coarseModuli_normalization_proper_dense {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B] {X : StackOver B}
    (W : IntegralClosedSubstack X) (ν : normalizationDatum X W) :
    IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩
      (closedSubstack_inherits_stack_properties X W) ν.nu ∧
    @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {y | ∃ a : StackFieldPoint ν.source.X.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (ν.nu.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
  refine ⟨normalization_morphism_proper X W ν, ?_⟩
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  refine Dense.mono ?_ ν.birationalDense
  rintro _ ⟨v, rfl⟩
  induction v using Quot.ind with
  | _ a =>
    -- Lift a representative in V through the second projection over its own field.
    let p := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left ν.birationalOpenMap.left
    have : (p.app ⟨op a.S⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff
        (X := twoFibreProductStack ν.nu.left ν.birationalOpenMap.left)
        (Y := ν.birationalOpen.X) p).mp ν.birationalProjectionEquivalence a.S
    obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (p.app ⟨op a.S⟩).toFunctor a.x
    refine ⟨⟨a.S, a.isSpecOfField, z.fst⟩, ?_⟩
    refine (congrFun (pointsMaps_choose_eq (X := ν.birationalOpen.X) (Y := W.W.toStack)
      ν.birationalOpenMap.left) (Quot.mk _ a : StackPoints ν.birationalOpen.X)).trans ?_
    refine ((Classical.choose_spec (stackPoints_map_continuous
      (X := ν.birationalOpen.X) (Y := W.W.toStack) ν.birationalOpenMap.left)).2 a).trans ?_
    -- The comparison in the fibre product identifies the two images in W.
    refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (W.W.toStack.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso
      (z.iso ≪≫ (ν.birationalOpenMap.left.app ⟨op a.S⟩).toFunctor.mapIso e).symm

end HodgeAtoms.Stack

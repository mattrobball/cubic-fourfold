module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.reduced_ideal_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.closed_substack_of_ideal_family
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On a closed subset `T` of the point space of a Deligne–Mumford stack `Y`, separated and of
finite type over `B`, there is a closed substack `W` of `Y` (the reduced induced structure) whose
field points are exactly the field points of `Y` with class in `T`. -/
@[blueprint "reduced_image.exists_closed_substack"]
theorem exists_closedSubstack_of_isClosed {B : Scheme.{u}} (Y : StackOver B)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (T : Set (dmFiniteTypeProperStacks.points Y.X))
    (hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Y.X) T) :
    ∃ W : ClosedSubstack Y.X, ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ T := by
  classical
  obtain ⟨U₀, p₀, hp₀E, hp₀S⟩ := hY.1.exists_etale_atlas
  let f₀ : U₀ → StackPoints Y.X := StackPoints.ofScheme p₀
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  have hf₀_cont : Continuous f₀ :=
    continuous_iSup_rng (i := U₀) (continuous_iSup_rng (i := p₀) continuous_coinduced_rng)
  let S₀ : TopologicalSpace.Closeds U₀ := ⟨f₀ ⁻¹' T, hTclosed.preimage hf₀_cont⟩
  let J₀ : U₀.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal S₀
  obtain ⟨J, hJ_iso, hJ_map, hJ_p₀, hJ_field⟩ :=
    exists_reduced_descended_ideal p₀ hp₀E hp₀S T hTclosed S₀ rfl
  obtain ⟨W, hW_iff, _⟩ := closedSubstack_of_ideal_family J hJ_iso hJ_map
  refine ⟨W, fun a => ?_⟩
  exact (hW_iff ⟨op a.S⟩ a.x).trans (hJ_field a)

end HodgeAtoms.Stack

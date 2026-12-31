module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.reduced_image_le_factor_closed

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a proper morphism sends a stack into every closed substack of a family `S`, then the
pushforward of every cycle is a combination of integral closed substacks lying in every member
of `S`. -/
theorem cyclePushforward_mem_span_of_mapsInto_closed {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (S : Set (ClosedSubstack Y.X))
    (hmem : ∀ C ∈ S, ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      C.objects.prop T ((p.left.app T).toFunctor.obj x))
    (z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k) :
    cyclePushforward hX hY p hp k z ∈ Submodule.span ℚ
      {c : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k |
        ∃ V : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
          (∀ C ∈ S, V.1.W ≤ C) ∧ c = Finsupp.single V 1} := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single w a =>
    rw [← Finsupp.smul_single_one, map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨V, r, d, -, hcomm, hdense, -, hEq, hZero⟩ :=
      cyclePushforward_single_spec hX hY p hp k w
    by_cases hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · let φ : StackInGroupoids.Hom w.1.W.toStack Y.X :=
        Pseudofunctor.StrongTrans.vcomp (w.1.W.inclusionOver X).left p.left
      have hle : ∀ C ∈ S, V.W ≤ C := fun C hC => by
        have hmem' : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
            (x : w.1.W.toStack.toSchPseudofunctor.obj T),
            C.objects.prop T ((φ.app T).toFunctor.obj x) := fun T x => hmem C hC T x.1
        exact reducedImage_le_of_factorClosed w.1 p V r hcomm hdense C
          (w.1.W.liftOver C p hmem') ⟨eqToIso (C.lift_comp_inclusion φ hmem')⟩
      rw [hEq hV, ← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨V, hV⟩, hle, rfl⟩)
    · rw [hZero hV]
      exact Submodule.zero_mem _

end HodgeAtoms.Stack

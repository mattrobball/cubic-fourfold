module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.reduced_image_le_factor_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a proper morphism sends an integral closed substack `w` of dimension `k` into an integral
closed substack `I` of dimension `k`, then the pushforward of `[w]` is a rational multiple
of `[I]`. -/
theorem cyclePushforward_single_of_mapsInto {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (w : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (I : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      w.1.W.objects.prop T x → I.1.W.objects.prop T ((p.left.app T).toFunctor.obj x)) :
    ∃ c : ℚ, cyclePushforward hX hY p hp k (Finsupp.single w 1) = Finsupp.single I c := by
  obtain ⟨V, r, d, -, hcomm, hdense, -, hEq, hZero⟩ :=
    cyclePushforward_single_spec hX hY p hp k w
  by_cases hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
  · let φ : StackInGroupoids.Hom w.1.W.toStack Y.X :=
      Pseudofunctor.StrongTrans.vcomp (w.1.W.inclusionOver X).left p.left
    have hmem' : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : w.1.W.toStack.toSchPseudofunctor.obj T),
        I.1.W.objects.prop T ((φ.app T).toFunctor.obj x) := fun T x => hmem T x.1 x.2
    have hle := reducedImage_le_of_factorTarget w.1 p V r hcomm hdense I.1
      (w.1.W.liftOver I.1.W p hmem') ⟨eqToIso (I.1.W.lift_comp_inclusion φ hmem')⟩
    have hfinite : I.1.dimension < ⊤ := by
      rw [I.2.1]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    have hVI : V = I.1 :=
      closedSubstack_eq_of_le_of_dimension_le V I.1 hle hfinite (I.2.1.trans hV.1.symm).le
    have hs : (⟨V, hV⟩ : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) = I := Subtype.ext hVI
    exact ⟨_, (hEq hV).trans (congrArg (fun J => Finsupp.single J _) hs)⟩
  · exact ⟨0, (hZero hV).trans (Finsupp.single_zero I).symm⟩

end HodgeAtoms.Stack

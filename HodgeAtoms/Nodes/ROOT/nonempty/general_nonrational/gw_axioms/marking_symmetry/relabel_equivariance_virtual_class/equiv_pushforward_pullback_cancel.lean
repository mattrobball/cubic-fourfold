module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel.cycle_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel.rational_chow_transport
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a proper fibrewise equivalence of separated finite-type Deligne–Mumford stacks over a field
that is flat of pure relative dimension zero, flat pullback is a left inverse to proper pushforward
in rational Chow groups (up to the `k + 0 = k` degree reindexing). -/
@[blueprint "relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel"]
theorem rationalChowFlatPullback_comp_pushforward_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y)
    (heEquiv : ∀ S : Scheme.{u}, (e.left.app ⟨op S⟩).toFunctor.IsEquivalence)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (heFlat : IsFlatMorphismDMStacks e.left)
    (hePure : IsPureRelativeDimensionDMStacks e.left 0)
    (k : ℤ) (α : rationalChowGroup X.X k) :
    rationalChowReindex (X := X.X) (Int.add_zero k)
      (rationalChowFlatPullback hX hY e heFlat 0 hePure k
        (chowProperPushforward K k hX hY e heProper α)) = α := by
  have hdesc : (rationalEquivalenceSubspace K X hX k) ≤
      (rationalEquivalenceSubspace K Y hY k).comap
        (cyclePushforward hX hY e heProper k) := by
    rw [rationalEquivalenceSubspace_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨W, hW, ν, f, rfl⟩
    exact principal_divisor_pushforward hX hY e heProper k W hW ν f
  exact equivPushforwardPullbackRationalChowTransport hX hY e heProper heFlat hePure k
    hdesc (fun β => equivPushforwardPullbackCycleQuotient hX hY e heEquiv heProper heFlat
      hePure k β) α

end HodgeAtoms.Stack

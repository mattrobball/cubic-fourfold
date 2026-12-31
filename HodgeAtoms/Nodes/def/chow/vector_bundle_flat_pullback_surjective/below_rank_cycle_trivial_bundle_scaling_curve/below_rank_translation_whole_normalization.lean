module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Step of `below_rank_translation_witness`: the stack of a normal integral scheme of
dimension `m + 1` over a field is separated of finite type Deligne-Mumford, carries a
whole integral closed substack of dimension `m + 1`, and that substack has a
normalization datum. -/
@[blueprint "below_rank_translation_whole_normalization"]
theorem belowRankTranslationWholeNormalization
    {K : Type u} [Field K] (T : Over (Spec (CommRingCat.of K)))
    (hi : IsIntegral T.left) (hn : IsNormalScheme T.left)
    (hs : IsSeparated T.hom) (hl : LocallyOfFiniteType T.hom) (hq : QuasiCompact T.hom)
    (hnoeth : IsLocallyNoetherian T.left) (m : ℤ)
    (hdimT : topologicalKrullDim T.left =
      (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)) :
    let S := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
    ∃ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S)
      (Z : IntegralSubstack.IntegralClosedSubstack S)
      (_ : IntegralSubstack.normalizationDatum S Z),
      Z.W.objects.prop = ⊤ ∧
        Z.dimension = (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) := by
  letI : IsIntegral T.left := hi
  letI : T.left.Over (Spec (CommRingCat.of K)) := ⟨T.hom⟩
  have hs' : IsSeparated (T.left ↘ Spec (CommRingCat.of K)) := hs
  have hl' : LocallyOfFiniteType (T.left ↘ Spec (CommRingCat.of K)) := hl
  have hq' : QuasiCompact (T.left ↘ Spec (CommRingCat.of K)) := hq
  have hS : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) := by
    have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) T hs hl hq
    have h1 : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))).X := by
      simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    have h2 : dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) := by
      simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    have h3 : dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) := by
      simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
    exact ⟨h1, h2, h3⟩
  obtain ⟨SW, htop, hdimSW⟩ :=
    chowSchemeCover_single_schemeWholeSubstack T.left hs' hl' hq'
  obtain ⟨ν⟩ := IntegralSubstack.dmStackNormalization_exists K
    (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) SW
  exact ⟨hS, SW, ν, htop, by rw [hdimSW]; exact hdimT⟩

end HodgeAtoms.Stack

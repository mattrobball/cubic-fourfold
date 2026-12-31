module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_empty_case
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_chart_frame
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A rank-`r` module that is not already free is trivialized over a nonempty
open by a finite surjective étale scheme cover. The frame belongs to the cover,
so stabilizer actions on the original stack are allowed. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.trivializing_open"]
theorem vectorBundleBelowRankCycleLocalizationTrivializingOpen
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
    (hr : ∀ (x : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r) :
    Nonempty (E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))))) ∨
    ∃ Z₀ : ClosedSubstack Y.X, Z₀ ≠ ClosedSubstack.top Y.X ∧
      ∃ (S : Over (Spec (CommRingCat.of K)))
        (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map S.hom)))
          (Z₀.openComplement Y).1),
        Nonempty S.left ∧ IsFiniteSurjectiveSchemeCoverDMStack (Z₀.openComplement Y).1 S p ∧
        IsRepresentableWith (HoldsViaSome @Etale) p.left ∧
        let T := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map S.hom))
        (IsDeligneMumford T.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack T ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack T) ∧
        Nonempty ((stackFiniteLocallyFree_pullback p.left
          (stackFiniteLocallyFree_pullback (Z₀.openComplement Y).2.left E)).carrier ≅
          CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
            (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
              (TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf T.X.toSchPseudofunctor T.X.isGroupoid))))) := by
  obtain ⟨U, p, hUaff, hUft, hEtU, hSurjU⟩ := exists_affine_etale_atlas Y hY.1 hY.2.2
  by_cases hNe : Nonempty U.left
  · obtain ⟨W, c, hWne, hWaff, hWft, hEtc, hQc, hFrame⟩ :=
      vectorBundleBelowRankCycleLocalizationTrivializingOpenChartFrame
        Y hY r E hr U p hUaff hUft hEtU hNe
    exact Or.inr (vectorBundleBelowRankCycleLocalizationTrivializingOpenFiniteOverOpen
      Y hY r E W c hWne hWaff hWft hEtc hQc hFrame)
  · exact Or.inl (vectorBundleBelowRankCycleLocalizationTrivializingOpenEmptyCase
      Y r E U p hSurjU ⟨fun x => hNe ⟨x⟩⟩)

end HodgeAtoms.Stack

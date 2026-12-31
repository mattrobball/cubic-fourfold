module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section.api
import StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.IntervalDescent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In rank zero a nowhere-vanishing section does not exist on a nonempty stack, and the rational
Chow groups of an empty stack vanish, so every rational Chow class is zero. -/
@[blueprint "chern_vanishing_rank_zero_chow_vanishes"]
theorem chernVanishingRankZeroChowVanishes
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hlf : (stackFiniteLocallyFree_toEtale F).IsLocallyFree)
    (ξ : (stackFiniteLocallyFree_toEtale F).sections)
    (hξ : IsNowhereVanishing ⟨Y, hY⟩ ⟨stackFiniteLocallyFree_toEtale F, hlf⟩ ξ)
    (hr : r = 0) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    γ = 0 := by
  subst r
  have hzero := stackFiniteLocallyFree_toEtale_hasRank hY.1 F 0 hF
  have hM : Limits.IsZero (stackFiniteLocallyFree_toEtale F) := by
    obtain ⟨q, hfree, hfin⟩ := hzero.exists_frames
    apply Stacks.SheafOfModules.isZero_of_coversTop q.coversTop
    intro i
    obtain ⟨e⟩ := hfin i
    have : IsEmpty (q.generators i).I := ⟨fun j => Fin.elim0 (e j)⟩
    refine Limits.IsZero.of_iso ?_ (asIso (q.generators i).π).symm
    exact TauCeti.SheafOfModules.isZero_free _
  have hEmpty : IsEmpty (StackPoints Y.X) := by
    apply stackPoints_isEmpty_of_not_nonempty_geometricPoint
    rintro ⟨x⟩
    obtain ⟨U, a, ha, hs⟩ := hY.1.exists_etale_atlas
    obtain ⟨R, hR⟩ := ((isRepresentableWith_iff a).mp hs).2.2 _ x.point
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    obtain ⟨w, _⟩ := hπ.surj ⟨⊥, Ideal.isPrime_bot⟩
    let f : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
    exact hξ.not_isZero U a ha (f w) hM
  exact (rationalChowGroup_subsingleton_of_isEmpty Y.X m).elim γ 0

end HodgeAtoms.Stack

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_a_zero_identity
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The total Chern operation of the trivial rank-one module is `1`: its degree-zero operation is
the identity and every positive-degree Chern operation vanishes. -/
@[blueprint "chern_vanishing_trivial_unit_chern"]
theorem chernVanishingTrivialUnitChern
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hU : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_unit Y.X).pullback x).rank t = 1) :
    (∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
      cast (congrArg (rationalChowGroup Y.X) (by omega : m - ((0 : ℕ) : ℤ) = m))
        (chernOperationsDMStacks Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU 0 m γ) = γ) ∧
    (∀ (i : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m), 1 ≤ i →
      chernOperationsDMStacks Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU i m γ = 0) := by
  set F := stackFiniteLocallyFree_unit Y.X with hFdef
  have hc1 : ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
      chernOperationsDMStacks Y hY F 1 hU 1 m γ = 0 := by
    intro m γ
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale F) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hU)
    obtain ⟨e0⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Y.X)
    have e : stackFiniteLocallyFree_toEtale F ≅
        SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor) := e0
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor)
        (SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) :=
      TauCeti.SheafOfModules.IsInvertible.of_iso
        (M := stackFiniteLocallyFree_toEtale F)
        (N := SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) e
    rw [(chernOperationsDMStacks_rank_one Y hY F hU
      (stackFiniteLocallyFree_toEtale F) (Iso.refl _) m γ).1,
      firstChernChowOperation_iso Y hY _ _ e m]
    exact firstChernChowOperation_unit_eq_zero Y hY m γ
  constructor
  · intro m γ
    exact chernOperationsPart3AZeroIdentity Y hY F 1 hU m γ
  · intro i m γ hi
    by_cases hi1 : i = 1
    · subst hi1
      exact hc1 m γ
    · have hi2 : 2 ≤ i := by omega
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf Y.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale F) :=
        etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hU)
      exact (chernOperationsDMStacks_rank_one Y hY F hU
        (stackFiniteLocallyFree_toEtale F) (Iso.refl _) m γ).2 i hi2

end HodgeAtoms.Stack

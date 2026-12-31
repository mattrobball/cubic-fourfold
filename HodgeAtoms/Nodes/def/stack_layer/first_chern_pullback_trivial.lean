module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso

/-!
# The first Chern class of a pullback of a trivial line vanishes
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a trivial module along a morphism of stacks is trivial. -/
theorem stackFiniteLocallyFree_pullback_iso_unit {W Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom W Z) (L : StackFiniteLocallyFreeModule Z)
    (e : L.carrier ≅ (stackFiniteLocallyFree_unit Z).carrier) :
    Nonempty ((stackFiniteLocallyFree_pullback g L).carrier ≅
      (stackFiniteLocallyFree_unit W).carrier) := by
  let i := (PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map g) _).mapIso
    ((SheafOfModules.forget _).mapIso e)
  exact ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso i⟩

/-- The first Chern class operation of a pullback of a trivial line on a stack vanishes. -/
theorem firstChernChowOperation_pullback_eq_zero_of_iso_unit {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y.X Z)
    (L : StackFiniteLocallyFreeModule Z)
    (e : L.carrier ≅ (stackFiniteLocallyFree_unit Z).carrier)
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L))]
    (m : ℤ) (x : rationalChowGroup Y.X m) :
    firstChernChowOperation Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0 := by
  obtain ⟨e1⟩ := stackFiniteLocallyFree_pullback_iso_unit g L e
  obtain ⟨e2⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e1
  obtain ⟨e3⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Y.X)
  have hu : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso
      (R := structureSheaf Y.X.toSchPseudofunctor)
      (M := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L))
      (N := SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) (e2 ≪≫ e3)
  exact (LinearMap.congr_fun (firstChernChowOperation_iso Y hY _ _ (e2 ≪≫ e3) m) x).trans
    (firstChernChowOperation_unit_eq_zero Y hY m x)

end HodgeAtoms.Stack
